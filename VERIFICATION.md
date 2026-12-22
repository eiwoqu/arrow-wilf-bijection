# Verification scope — 22 December 2026

## Checks actually performed

- Python's standard-library checker passed for all permutations of lengths zero through seven: 5,914 inputs and 29,570 per-permutation assertions, plus command-line round trips. It compares the published implementation with a separate reference and checks both inverse compositions and Foata fixed-point computation.
- Three externally acquired foundation source files matched the SHA-256 values in `companion/prior-inputs.json`.
- The compact package was built locally with Lean 4.33.0, release commit `d8b18978322de05a8f3dba51ef03cf5461676c17`, Mathlib revision `db584cd6d46c92f209a44c0f1c829460d327499d`, and the other manifest-pinned dependencies. Existing retained upstream binary caches were restored offline. No old project proof oleans were used as substitutes for compiling this package's sources.
- The initial package configuration failed because it declared only the last prerequisite module as a library root. The released compact configuration explicitly declares all three prerequisite roots. That packaging-only correction passed `lake --no-cache build FixedPointTransfer`. Across the initial and corrected builds, all thirteen local library modules and all three prerequisite modules were compiled from source. Lake's total 966 jobs include cached dependency checks; they are not 966 locally rebuilt source modules.
- `lake --no-cache env lean Audit.lean` passed. All fourteen inspected declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
- `lake --no-cache env leanchecker --verbose FixedPointTransfer` replayed all thirteen local library modules successfully. A separate invocation successfully replayed the three upstream foundation modules.
- All fourteen local Lean source files, including Audit, remain byte-identical to the preserved source assembly. No proof was edited to obtain a successful build.

## What these checks do not establish

This was a local restored-cache package build, not a clean-machine installation test, an upstream Mathlib source rebuild or a complete end-to-end test of the acquisition script on a new machine. Lean's `leanchecker` uses the same kernel and imported environments; it is not a different proof assistant or a fresh replay of every system and Mathlib declaration.

The formalization checks the specified mathematical relation and resulting bijection. It uses a noncomputable classical-choice wrapper. It is not an executable linear-time Lean implementation. The Python code has no formal refinement theorem identifying it with the Lean map on every input. Runtime complexity, the full general-pattern interface and the factorial formulas are not formalized here.

The original manuscript/PDF is preserved. Its historical statements about earlier checking remain historical; this document records the later corrected-package checks. The PDF was not newly typeset or visually reviewed during this release assembly. Formal and finite verification do not establish historical originality, external peer review or journal acceptance.
