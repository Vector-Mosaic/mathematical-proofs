import Verify

/-! Print the local declaration graph in the imported environment.
    From the built package directory containing roots.txt and flat sources:
    lake env lean -DwarningAsError=true --stdin < Dependencies.lean > dependencies.json -/

open Lean
namespace ProofNavigation

structure Node where
  name : String
  module : String
  alsoIn : Array String
  kind : String
  isPrivate : Bool
  isInternal : Bool
  range : Option (Array Nat)
  selection : Option (Array Nat)
  inherited : Bool
  typeRefs : Array Nat
  bodyRefs : Array Nat
  structureRefs : Array Nat
  deps : Array Nat
  component : Nat := 0
  deriving Inhabited, ToJson

structure Component where
  members : Array Nat
  deps : Array Nat
  roots : Array Nat := #[]
  deriving Inhabited, ToJson

def span (r : DeclarationRange) : Array Nat :=
  #[r.pos.line, r.pos.column, r.endPos.line, r.endPos.column]

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def unique (xs : Array Nat) : Array Nat := (Std.HashSet.ofArray xs).toArray.qsort

/-- Additional links for kernel declarations with no ordinary value. -/
def structural : ConstantInfo → Array Name
  | .inductInfo d => d.ctors.toArray
  | .ctorInfo d => #[d.induct]
  | .recInfo d => d.all.toArray ++ d.rules.toArray.map (·.ctor)
  | _ => #[]

def body (c : ConstantInfo) : Array Name :=
  match c with
  | .recInfo d => d.rules.toArray.flatMap (·.rhs.getUsedConstants)
  | _ => ((c.value? true).map Expr.getUsedConstants).getD #[]

/-- Leave cycles in the raw graph intact. Emit the condensation DAG separately. -/
def condense (nodes : Array Node) (roots : Array Nat) :
    CoreM (Array Node × Array Component) := do
  let groups := SCC.scc (List.range nodes.size) (fun i => nodes[i]!.deps.toList)
  -- A forward edge will point at this sentinel and fail the order check.
  let mut ids := Array.replicate nodes.size nodes.size
  let mut dag : Array Component := #[]
  for g in groups do
    let k := dag.size
    for i in g do ids := ids.set! i k
    let deps := unique (g.toArray.flatMap fun i => nodes[i]!.deps.map (ids[·]!))
    let deps := deps.filter (· != k)
    unless deps.all (· < k) do throwError "unexpected SCC order"
    dag := dag.push { members := g.toArray.qsort, deps }
  for root in roots do
    let mut seen : Std.HashSet Nat := {ids[root]!}
    for j in [:dag.size] do
      let k := dag.size - 1 - j
      if seen.contains k then
        for d in dag[k]!.deps do seen := seen.insert d
        dag := dag.modify k fun a => { a with roots := a.roots.push root }
  return (nodes.mapIdx fun i n => { n with component := ids[i]! }, dag)

/-- Only modules imported from local flat sources. Read the environment owner
    when two modules independently emitted the same auxiliary declaration. -/
def extract (rootText : String) : CoreM Json := do
  let env ← getEnv
  let mut modules := #[]
  for entry in ← (← IO.currentDir).readDir do
    if entry.path.extension != some "lean" then continue
    let m := entry.path.fileStem.get!.toName
    if m == env.mainModule then continue
    unless (env.getModuleIdx? m).isSome do throwError "local module not imported: {m}"
    modules := modules.push m
  modules := modules.qsort Name.lt
  let mut owners : Std.HashMap Name (Array Name) := {}
  for m in modules do
    let idx := (env.getModuleIdx? m).get!
    for c in env.header.moduleData[idx.toNat]!.constants do
      if env.getModuleIdxFor? c.name != some idx then
        let some active := env.find? c.name | throwError "missing copy of {c.name}"
        unless active.type == c.type && active.value? true == c.value? true do
          throwError "imported copies differ for {c.name}"
      owners := owners.insert c.name ((owners.getD c.name #[]).push m)
  let mut names := #[]
  let mut external := #[]
  let mut printed : Std.HashSet String := {}
  for n in owners.keysArray.qsort Name.lt do
    let some i := env.getModuleIdxFor? n | throwError "missing owner of {n}"
    let m := env.header.moduleNames[i.toNat]!
    if !owners[n]!.contains m then
      external := external.push <| Json.mkObj [("name",toJson n.toString), ("module",toJson m.toString),
        ("alsoIn",toJson (owners[n]!.map Name.toString))]
      continue
    if printed.contains n.toString then throwError "ambiguous printed name {n}"
    printed := printed.insert n.toString
    names := names.push n
  let mut index : Std.HashMap Name Nat := {}
  for i in [:names.size] do index := index.insert names[i]! i
  let refs := fun ns : Array Name => unique (ns.filterMap index.get?)
  let mut roots := #[]
  for line in rootText.splitOn "\n" do
    let s := line.trimAscii.toString
    if s.isEmpty then continue
    let some id := index[s.toName]? | throwError "unknown local root: {s}"
    if roots.contains id then throwError "duplicate root: {s}"
    roots := roots.push id
  if roots.isEmpty then throwError "no roots"
  let mut nodes := #[]
  for n in names do
    let some c := env.find? n | throwError "unknown declaration {n}"
    let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    let direct ← findDeclarationRangesCore? n
    let loc ← if direct.isSome then pure direct else findDeclarationRanges? n
    let t := refs c.type.getUsedConstants
    let v := refs (body c)
    let a := refs (structural c)
    nodes := nodes.push ({
      name := n.toString, module := m.toString
      alsoIn := (owners[n]!.filter (· != m)).map Name.toString
      kind := kind c, isPrivate := isPrivateName n, isInternal := n.isInternal
      range := loc.map (span ·.range), selection := loc.map (span ·.selectionRange)
      inherited := direct.isNone && loc.isSome
      typeRefs := t, bodyRefs := v, structureRefs := a, deps := unique (t ++ v ++ a)
    } : Node)
  let (ns, dag) ← condense nodes roots
  return Json.mkObj [("version", toJson 1), ("lean", toJson Lean.versionString),
    ("modules", toJson (modules.map Name.toString)), ("roots", toJson roots),
    ("nodes", toJson ns), ("components", toJson dag), ("externalCopies", toJson external)]

end ProofNavigation

run_cmd do
  let data ← Lean.Elab.Command.liftCoreM (ProofNavigation.extract (← IO.FS.readFile "roots.txt"))
  IO.println data.compress
