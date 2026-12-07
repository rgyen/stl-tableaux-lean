# Validation

Run the checks from the repository root using the pinned toolchain and
dependencies. [Installation](../README.md#installation-and-quick-check) ·
[Toolchain](../lean-toolchain) · [Dependency revisions](../lake-manifest.json)

## Default library and tests

Choose the smoke check for the public results or the full check for all
default tests.

```sh
python3 scripts/check_formalization.py --smoke --lsp
python3 scripts/check_formalization.py --full --lsp
```

| Mode | Lake build targets | Additional Lean checks |
|---|---|---|
| `--smoke` | `STLTableaux` | [Main theorem axiom checks](../STLTableauxTest/Axioms/Claims.lean) and [public import examples](../STLTableauxTest/Regression/LibraryImportChecks.lean). |
| `--full` | `STLTableaux`, `STLTableauxTest` | The seven named axiom and interface checks in the [validation script](../scripts/check_formalization.py), then the Lean files directly under [Regression](../STLTableauxTest/Regression/) and [Audit](../STLTableauxTest/Audit/). |

Both modes check import boundaries and run the Python tests in `scripts/tests/`.
The direct axiom, interface and regression invocations treat compiler warnings
as errors. The supplemental `Audit/` invocations retain warnings as diagnostics.
The [whole-library axiom check](../STLTableauxTest/Axioms/Library.lean), included in
full mode, checks the loaded production declarations against `propext`,
`Classical.choice` and `Quot.sound`.

With `--lsp`, the script waits for complete language-server diagnostics on
[STLTableaux](../STLTableaux.lean), [RawBranchwiseRank](../STLTableaux/Closure/Expansion/RawBranchwiseRank.lean)
and [HatModelChecking](../STLTableaux/ModelChecking/Reduction/HatModelChecking.lean).
Errors fail the check. Warnings appear in the logs.

A passing run reports `smoke: PASS` or `full: PASS`. Each run writes step logs
and `summary.json` under `.formalization-build/validation/smoke/` or
`.formalization-build/validation/full/`. On failure, the script prints the
failed step and its log path.

## Validation record for `9c135cc`

The local and GitHub Actions runs of `--full --lsp` both reported `full: PASS`.
All 73 steps passed in both runs, and all three LSP checks completed with zero
errors and warnings. [Run #6](https://github.com/rgyen/stl-tableaux-lean/actions/runs/47643483987) · [proof-evaluation-logs](https://github.com/rgyen/stl-tableaux-lean/actions/runs/47643483987/artifacts/15986865518)

The uploaded `stl-tableaux-lean-source.tar.gz` and the archive rebuilt locally
from this commit were byte-identical. Both had SHA-256
`cf5867b92e623429f9d8fe221a7da2a8b492bcc7f4e4cb7e6b8b4d4943fbd293`. [proof-source](https://github.com/rgyen/stl-tableaux-lean/actions/runs/47643483987/artifacts/15986780916)

## Archived proofs and tests

To compile the archived proofs and their dedicated checks, run the separate
archive target.

```sh
lake build STLTableauxArchive
```

This target builds `STLTableauxArchiveProofs` from `old/STLTableauxArchive/`
and the test modules in `old/STLTableauxTest/`. To compile both default targets
and the archive together, use `lake build STLTableaux STLTableauxTest STLTableauxArchive`.
[Build target definitions](../lakefile.toml)
