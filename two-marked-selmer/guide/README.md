# Reading the Lean declaration graph

The [reader](../reader.html) already includes all the source files and the graph. Its search, links, worked example and dependency paths run locally. To regenerate it, finish [the source build](../verification/README.md) first. Use the following commands from the directory that contains `reader.html`. The [Lean exporter](Dependencies.lean) reads the compiled environment. The [reader builder](build.py) combines its output with the source, [chapter links](landmarks.json) and [template](reader.html.in). Python 3.10+ needs no extra packages.

```sh
set -e
cd lean
nav="$(cd ../guide && pwd)"
lake env lean -DwarningAsError=true --stdin < "$nav/Dependencies.lean" > "$nav/dependencies.json"
python3 -I "$nav/build.py" "$nav/dependencies.json" --out "$nav/rebuilt.html"
cmp ../reader.html "$nav/rebuilt.html"
```

Use the JSON only after a successful exit. The Lean script imports the compiled `Verify` environment. Regenerate it after rebuilding changed proofs. It reads one ordinary dotted Lean name per nonblank line from `roots.txt`. It fails on an unknown or duplicate root or a local source file absent from the imports. It performs no build, network request, or new proof verification.

## Reading the JSON

The top level has `version` (format version 1), `lean` (Lean version), `modules`, `nodes`, `roots`, `components` and `externalCopies`. All IDs are **zero-based array indices** valid within this export. Match across exports by declaration name. Every edge points **from the user of a declaration to its dependency**.

* `roots` contains node IDs in file order. All other local declarations are also present, including those outside these closures.
* `nodes[i]` has Lean's printed `name`, active owner `module`, kernel `kind`, and Lean's `isPrivate` and `isInternal` flags. These flags do not classify all generated declarations. `alsoIn` lists other local modules emitting the same name. The exporter checks their types and ordinary values against the active declaration. When the active owner is external, `externalCopies` records the name, owner and local emitters separately.
* `range` and `selection` are either null or `[startLine, startColumn, endLine, endColumn]` for the whole declaration and the selected name. These are Lean positions with one-based lines, zero-based columns and an exclusive end. `inherited` means Lean supplied a fallback location, typically the parent inductive for a recursor. Generated declarations often have no range. Resolve source as `module + ".lean"` in this flat package.
* `typeRefs` and `bodyRefs` contain direct local node IDs from `Expr.getUsedConstants` on the type and value. The value includes theorem proofs and opaque bodies via `ConstantInfo.value? true`. For recursors, `bodyRefs` uses the right-hand sides of the reduction rules. `structureRefs` links inductives to their constructors, constructors to their inductive, and recursors to the inductives and constructors named in their rules. `deps` is the sorted union. Use the two expression lists alone for a strictly expression-based trace.
* `component` indexes the strongly connected component of the node in the full graph. The raw references can have cycles, for instance between an inductive and its constructors. Collapsing these components gives an acyclic graph that retains every dependency path.
* `components[j].members` contains node IDs, `.deps` contains component IDs strictly **less than** `j`, and `.roots` contains the node IDs of all selected roots reaching this component, including roots in the component. An empty list means the component is outside the selected closures.

For a path between two declarations, traverse `nodes[i].deps` and retain each predecessor. For the full dependency set of one root, collect all members of components whose `roots` includes its node ID. To work from foundations toward that root, visit those components in increasing index order.

## Scope

The graph follows declarations in imported local modules, including private proofs, generated lemmas, instances and projections. It stops at external declarations such as Mathlib and TauCeti. Compiler-only symbols lacking kernel declarations are omitted. It does not describe tactic execution, code generation, unused imports, semantic importance or logical necessity. A path records use in these elaborated terms and kernel structures. Alternative proofs might use different dependencies. The graph supplements the package's proof checks.
