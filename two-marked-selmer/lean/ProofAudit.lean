import Lean

/-!
# Audit a closed theorem against a separately supplied proposition

The command takes a declaration name, never an application or an inferred
proof term. It compares the entire declared type. The release target must
have no leading parameters or premises, including through a definition.
Quantifiers inside the requested statement are preserved.
-/

open Lean Elab Command

namespace TwoMarked.ProofAudit

private def requireClosed (what : String) (e : Expr) : TermElabM Unit := do
  if e.hasMVar || e.hasFVar || e.hasLooseBVars || e.hasLevelParam then
    throwError "{what} is not closed"
  if e.hasSorry then
    throwError "{what} contains a proof placeholder"

private def requireKernel {α : Type} (what : String) (v : Except Kernel.Exception α) :
    TermElabM α := do
  match v with
  | .ok a => return a
  | .error e => throwError "kernel rejected {what}\n{e.toMessageData (← getOptions)}"

private def requireProp (env : Environment) (what : String) (e : Expr) :
    TermElabM Expr := do
  requireClosed what e
  let sort ← requireKernel what (Kernel.check env {} e)
  unless ← requireKernel what (Kernel.isDefEq env {} sort (mkSort .zero)) do
    throwError "{what} is not a proposition"
  let head ← requireKernel what (Kernel.whnf env {} e)
  if head.isForall then
    throwError "{what} has a leading parameter or premise\n{head}"
  return head

private def allowed (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

/-- Lean's transitive axiom collector includes theorem bodies and types.
Also inspect the supplied type independently, before any reduction can
erase a dependency from either statement. -/
private def auditRoots (env : Environment) (roots : Array Name) : TermElabM (Array Name) := do
  let mut used : NameSet := {}
  for root in roots do
    unless (env.toKernelEnv.find? root).isSome do
      throwError "missing kernel declaration {root}"
    for ax in ← collectAxioms root do
      unless allowed ax do
        throwError "unapproved axiom {ax} reachable from {root}"
      used := used.insert ax
  return used.toArray.qsort Name.lt

private def audit (name : Name) (stx : Syntax) : TermElabM Unit := do
  let expected ← Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType stx (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  if ← MonadLog.hasErrors then
    throwError "cannot audit after target elaboration errors"
  let env ← getEnv
  let some (.thmInfo d) := env.toKernelEnv.find? name
    | throwError "{name} is not a checked theorem declaration with a proof body"
  unless d.levelParams.isEmpty do
    throwError "{name} has universe parameters"
  let head ← requireProp env "requested statement" expected
  withOptions (fun o => o.setBool `pp.fullNames true) do
    let target ← Meta.ppExpr expected
    if expected.consumeMData.isConst && head != expected.consumeMData then
      let expanded ← Meta.ppExpr head
      logInfo m!"Audit target for {name}\n{target}\nTarget in weak head normal form\n{expanded}"
    else
      logInfo m!"Audit target for {name}\n{target}"
  let _ ← requireProp env "declared statement" d.type
  requireClosed "proof" d.value
  unless ← requireKernel "target comparison" (Kernel.isDefEq env {} d.type expected) do
    throwError "theorem {name} has type\n  {d.type}\nexpected\n  {expected}"
  let inferred ← requireKernel "proof body" (Kernel.check env {} d.value)
  unless ← requireKernel "proof type" (Kernel.isDefEq env {} inferred d.type) do
    throwError "proof of {name} does not match its declaration"
  let used ← auditRoots env (#[name] ++ d.type.getUsedConstants ++ expected.getUsedConstants)
  withOptions (fun o => o.setBool `pp.fullNames true) do
    let statement ← Meta.ppExpr d.type
    logInfo m!"#audit_theorem passed for {name}\nDeclared  {statement}\nTransitive axioms  {used.toList}"

elab "#audit_theorem " id:ident " : " target:term : command => do
  let name ← resolveGlobalConstNoOverload id
  runTermElabM fun _ => audit name target

end TwoMarked.ProofAudit
