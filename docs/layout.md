# Source layout

`STLTableaux.lean` imports the production library. Domain imports under
`STLTableaux/` collect syntax, semantics, rules, closure, tableau construction,
finiteness, automata, model checking, and examples. Finiteness contains the
derivations, clock allocation, bounds, and finite correctness proofs.
Signal semantics is defined in `Semantics/Signals.lean`. Interval-predicate
satisfaction is defined in `Semantics/IntervalSemantics.lean`.

`STLTableauxTest/` contains interface and axiom checks, regressions, and
supplemental checks. Lake builds the test library as a separate target.
The import check catches production imports of test modules. [Import check](../scripts/check_library_imports.py)

The correspondence guide connects theorem numbers to Lean declarations and
their checks. [Correspondence](correspondence.md)

The finiteness library includes lemmas on merging interval predicates using
their checking intervals. [Checking intervals](checking-intervals.md)

Add new library modules to the corresponding domain import. Update the
correspondence guide when theorem numbers or Lean declarations change.

## Archived proof modules

The optional `STLTableauxArchive` library contains the alpha-conversion
versions of closure completeness and Lemma 4.13, the complete-round and
orbit rankings, and the orbit proof of C.15 in `Closure/`. Their interface,
dependency and fixed-order checks are in `Checks/`. The earlier final-jump
reachability predicate is in `Automata/`. Build them with
`lake build STLTableauxArchive`.

The default `import STLTableaux` exports `tnf_exists_of_compatible`, literal
ranking and closure completeness, and the permutation extending the incoming
clock assignment in the finite tableau construction.
[Default import regression](../STLTableauxTest/Regression/ArchivedClosureImportChecks.lean)
