# Third-party attribution and external inputs

## trureturing foundation modules

The formalization uses three foundation modules from [trureturing PR 9968](https://github.com/the-omega-institute/trureturing/pull/9968), publicly merged on 25 September 2026. Source revision: `d7b1e4e9ad15b458329f9076645d9889060a3a7e`.

- `D5/S3/Combinatorics/ArrowWilfDefs.lean`
- `D5/S3/Combinatorics/ArrowWilfCharacterization.lean`
- `D5/S3/Combinatorics/ArrowWilfFixedInsertion.lean`

These source files are excluded from this distribution. The [pinned source directory](https://github.com/the-omega-institute/trureturing/tree/d7b1e4e9ad15b458329f9076645d9889060a3a7e/D5/S3/Combinatorics) supplies the inputs. `prior-inputs.json` fixes each byte digest and `bring_prior.py` checks all three before local import. The prior project's final counting and equivalence modules are not part of the local proof's import closure.

The [LICENSE at that exact revision](https://github.com/the-omega-institute/trureturing/blob/d7b1e4e9ad15b458329f9076645d9889060a3a7e/LICENSE) is Apache-2.0, with upstream copyright attribution to The Omega Institute. A verbatim copy is supplied in `LICENSES/trureturing-Apache-2.0.txt` at the distribution root. No separate override was visible in the three inspected module sources. Applicable upstream notices must remain intact if those sources are imported and later redistributed; whether an additional upstream NOTICE applies was not independently confirmed here. The current source artifact avoids that additional source-redistribution step.

The compact upstream package configuration and pin manifests adapt upstream metadata. For this distribution the prior library root list explicitly includes all three prerequisites; the original one-root compact configuration failed to schedule its sibling imports. This packaging correction changes no proof source. Upstream-derived metadata retains its applicable license rather than being relabelled exclusively as our original software.

## Other dependencies

Lean 4.33.0, Mathlib and its inherited packages are external dependencies. Their sources, compilers and binary caches are excluded. Exact Git URLs and revisions are in the Lake manifests. Each dependency retains its upstream license; the MIT/CC BY notices for this project's original material do not apply to it.

Acquire all external inputs only in a separate extracted working copy, preserve the upstream terms and attribution, and do not silently repackage the resulting populated build tree as this reviewed source artifact. See `REPRODUCIBILITY.md` at the distribution root.
