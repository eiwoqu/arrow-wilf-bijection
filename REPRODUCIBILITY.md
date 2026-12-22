# Reproduction

All initial commands below run from the distribution root. The tree deliberately excludes upstream foundation source, dependency checkouts, compiled caches and a Lean installation. Acquire dependencies only in a separate extracted working copy. Do not repackage a populated build directory as the public source artifact.

## Source integrity and Python

Python 3 and its standard library are sufficient:

```sh
python3 -B companion/check_integrity.py
python3 -B companion/python/fixed_point_transfer.py 3 5 1 2 6 4
python3 -B companion/python/fixed_point_transfer.py --inverse 4 5 6 2 3 1
python3 -B companion/python/check_linear_implementation.py --max-n 7
```

The forward example is 456231 and its inverse is 351264. The finite checker covers 5,914 inputs through length seven, compares two implementations and checks both inverse compositions. Its JSON output includes resolved file locations; keep any machine-specific output out of republished source bundles. Integrity hashes establish byte identity, not trust, mathematical correctness or priority.

## Lean 4.33.0

Install the official Lean **4.33.0** distribution separately and put its `bin` directory on PATH. The `leanchecker` executable must be available from that distribution. The package fixes Mathlib at `db584cd6d46c92f209a44c0f1c829460d327499d` and fixes all other inherited Git revisions in its manifests.

The commands in this acquisition section require network access and may fetch substantial dependencies. They are provided for readers; the recorded local acceptance instead used retained, pinned source snapshots and binary caches.

```sh
lean --version
lake --version
# Obtain the exact three external input files in a separate sibling checkout.
git clone --filter=blob:none --no-checkout https://github.com/the-omega-institute/trureturing.git ../upstream-c2
git -C ../upstream-c2 restore --source=d7b1e4e9ad15b458329f9076645d9889060a3a7e -- D5/S3/Combinatorics/ArrowWilfDefs.lean D5/S3/Combinatorics/ArrowWilfCharacterization.lean D5/S3/Combinatorics/ArrowWilfFixedInsertion.lean
python3 -B companion/bring_prior.py ../upstream-c2
python3 -B companion/prepare_dependencies.py
cd companion/formal/project
lake --no-cache env lean --version
lake exe cache get
lake --no-cache build FixedPointTransfer
lake --no-cache env lean Audit.lean
lake --no-cache env leanchecker --verbose FixedPointTransfer
lake --no-cache env leanchecker --verbose D5.S3.Combinatorics.ArrowWilfDefs D5.S3.Combinatorics.ArrowWilfCharacterization D5.S3.Combinatorics.ArrowWilfFixedInsertion
```

The importer checks the exact external-source byte digests. The acquisition script fetches manifest-pinned dependency sources and refuses existing mismatched or dirty checkouts. It neither installs Lean nor builds the proofs. `cache get` obtains standard upstream binary caches; it is not a local proof that all Mathlib source builds from scratch. No dependency update command is needed or recommended.

Expected Audit output includes fourteen axiom lists using only `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`. The first replay command covers all thirteen local library modules; the second covers the three foundation modules. See [VERIFICATION.md](VERIFICATION.md) for the actual successful local scope and its limits.

## Preserved manuscript

`manuscript.tex` is a single-file source with an embedded bibliography. Its matching PDF is preserved from the original assembly. To typeset a separate local copy with a suitable pdfLaTeX/TeX Live installation:

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error manuscript.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error manuscript.tex
```

The current release assembly did not rerun these TeX commands. Rebuilding may change PDF metadata and byte hashes. Preserve the supplied original if comparing its SHA-256.
