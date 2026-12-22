# Prior work and contribution boundary

## C2 was already proved

[Zhou and Yu, arXiv:2609.29392v1](https://arxiv.org/html/2609.29392v1), defines the arrow patterns and asks the equality between avoiders of (12; 3→3) and (23; 1→1). [trureturing PR 9968](https://github.com/the-omega-institute/trureturing/pull/9968) publicly supplied a proof, merged on 25 September 2026. It predates this project's work. The fixed source revision used here is `d7b1e4e9ad15b458329f9076645d9889060a3a7e`.

The [prior equivalence module](https://github.com/the-omega-institute/trureturing/blob/d7b1e4e9ad15b458329f9076645d9889060a3a7e/D5/S3/Combinatorics/ArrowWilfEquivalence.lean) obtains the all-positive-degree equality by equating two counting formulas through a shared correction sum. We do not claim the C2 equality as a new result.

## What this artifact studies

The subject is a particular elementary one-letter realization with an explicit inverse and linear implementation. It preserves the specified entire subword and sends the greatest Foata-inverse fixed point to the corresponding least one. The construction provides a direct bijective proof of an already resolved equivalence.

The mathematical argument of this note develops that rule and its inverse; the formalization reuses the prior definitions, arrow-pattern characterization and fixed-point insertion foundations. Its actual local import closure contains precisely `ArrowWilfDefs`, `ArrowWilfCharacterization` and `ArrowWilfFixedInsertion`. It does not import the prior final equivalence or counting modules. Therefore this is a separate construction using acknowledged shared foundations, not a claim of total independence from earlier work or a first resolution.

The equality, factorial formula, fiber-count deductions and mere existence of a subword-preserving bijection are not candidate new discoveries. [Deutsch and Elizalde](https://arxiv.org/abs/0904.2792) supply classical largest/smallest fixed-point context. Existing cycle/list transformations, including work cited in the manuscript, must remain part of any fuller comparison; the present bounded search does not exclude all equivalent constructions.

The exact citation for the account described in the preserved manuscript is: **Jamar Johnson, *The arrow patterns (12;3→3) and (23;1→1) are arrow-Wilf-equivalent*, version 3, 30 November 2026, DOI [10.5281/zenodo.24667879](https://doi.org/10.5281/zenodo.24667879)** ([record](https://zenodo.org/records/24667879)). The preserved manuscript uses a descriptive bibliography label; this cover document supplies the precise title and version without changing the historical manuscript/PDF. The official record metadata and its archived source were checked in a separate bounded primary-source comparison. Johnson uses algebraic reductions and explicitly supplies no direct bijection. The manuscript records overlap in the factorial single sum and algebraic reductions; these are not candidate new contributions of this artifact. The compared trureturing problem account likewise does not provide a direct map between the two avoider classes, although it does provide separate bijective decompositions for counting. Absence of the particular cross-class rule from these sources does not exclude an equivalent construction elsewhere.

No global-first construction claim or independent peer-review certification is made. Formal correctness, implementation tests, historical originality and publication value are separate questions.
