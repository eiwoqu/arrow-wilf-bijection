# A one-letter bijection for fixed-point subword transfer

**Project lead and releasing author: Xuchen Zhang.** AI systems contributed substantively to proof development, formalization, implementation, checking and writing. See [CONTRIBUTIONS.md](CONTRIBUTIONS.md). This is a research manuscript and source artifact; it has not undergone independent human peer review.

The map gives a concrete direct bijection for an already proved arrow-Wilf equivalence. It is not a first solution of C2, and no global-first claim is made for its construction. The bounded comparison does not exclude an equivalent classical or differently named map. See [PRIOR.md](PRIOR.md).

## Mathematical object

Fixed points refer to the Foata inverse obtained by cutting a word before its left-to-right maxima: they are singleton record blocks, rather than positions where the one-line value equals its index. The map fixes the no-fixed-point sector. Otherwise it sends the greatest Foata-inverse fixed point m to the least fixed point n + 1 − m, preserving the specified low-to-high subword letter for letter after relabelling. A one-letter local move and its explicit inverse realize this transfer.

The candidate increment is the specified reversible rule and its linear implementation. The C2 equality, factorial single sum, general fiber counts and existence of a suitable subword-preserving bijection are not presented as new discoveries.

## Files and reproduction

- [Original manuscript PDF](manuscript.pdf) and [original single-file TeX](manuscript.tex), retained byte for byte. The historical manuscript has an empty author line and records the state of checks when it was assembled; current attribution and package validation are supplied by this release's cover documents.
- [Python implementation](companion/python/fixed_point_transfer.py) and finite checker.
- [Lean theorem statement](companion/formal/project/FixedPointTransfer/Statements.lean), complete local proof sources, and byte-pinned external-input metadata.
- [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for exact commands and [VERIFICATION.md](VERIFICATION.md) for the checks actually completed.

From this directory, using Python 3 with its standard library:

```sh
python3 -B companion/check_integrity.py
python3 -B companion/python/fixed_point_transfer.py 3 5 1 2 6 4
python3 -B companion/python/check_linear_implementation.py --max-n 7
```

Lean 4.33.0, pinned dependency sources and three separately acquired upstream foundation modules are required for the formal build. The corrected compact Lake configuration has passed a local restored-cache build, fourteen axiom queries and kernel replay of thirteen local modules plus three upstream foundation modules. This is not a clean-machine installation test or a full Mathlib rebuild.

The Lean map uses classical choice over a proved unique relation. No executable Lean algorithm, universal Python refinement theorem or formal runtime bound is claimed. Finite Python checks cover all 5,914 permutations through length seven and do not replace the mathematical proof.

## License and attribution

Original paper and prose documentation: **CC BY 4.0**. Original implementation and formalization code: **MIT**. External material retains its own license and is not relicensed by this distribution. Read [LICENSE.md](LICENSE.md) and [third-party attribution](companion/THIRD_PARTY.md).

The three upstream Lean source files, dependency repositories/caches, compiler, logs, private research records and account/contact details are excluded. The public scholarly/dependency source URLs are retained for credit and reproducibility.
