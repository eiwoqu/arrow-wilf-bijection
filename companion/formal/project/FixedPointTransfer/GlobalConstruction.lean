import FixedPointTransfer.Semantics

set_option autoImplicit false

namespace FixedPointTransfer

open D5.S3.Combinatorics.ArrowWilfDefs
open D5.S3.Combinatorics.ArrowWilfFixedInsertion

/-- Removing a singleton record block preserves every other singleton decision. -/
theorem singletonAt_erase_iff {p : List ℕ} (hp : p.Nodup) {m a : ℕ}
    (hm : IsFixed p m) (ha : a ∈ p) (hma : m ≠ a) :
    singletonAt a (p.erase m) ↔ singletonAt a p := by
  have hnd : (p.erase m).Nodup := hp.erase m
  have hnot : m ∉ p.erase m := hp.not_mem_erase
  have ha' : a ∈ p.erase m := (List.mem_erase_of_ne hma.symm).mpr ha
  have hrestore : fixedInsert m (p.erase m) = p :=
    (fixedInsert_erase_eq_iff_hat_fixed hp hm.1).mpr hm.2
  have hpres := singletonAt_fixedInsert_iff hnd hnot ha' hma
  rw [hrestore] at hpres
  exact hpres.symm

/-- Words with an actual maximum Foata fixed point `m`. -/
def SourceMax (m : ℕ) := {p : List ℕ // p.Nodup ∧ IsMaxFixed p m}

/-- The residual `X` fiber after deleting `m`, with membership and nodup retained. -/
def ResidualX (m : ℕ) :=
  {w : List ℕ // w.Nodup ∧ m ∉ w ∧ ∀ a, m < a → ¬ singletonAt a w}

/-- The forward part of the first stage of the global algorithm. -/
def eraseMaximum (m : ℕ) (p : SourceMax m) : ResidualX m :=
  ⟨p.1.erase m, p.2.1.erase m, p.2.1.not_mem_erase, by
    intro a hma hsingle
    have hamem : a ∈ p.1 := List.mem_of_mem_erase (singletonAt_mem hsingle)
    have hne : m ≠ a := by omega
    have hs := (singletonAt_erase_iff p.2.1 p.2.2.1 hamem hne).mp hsingle
    have hf := (isFixed_iff_singletonAt p.2.1 a).mpr hs
    have hle := p.2.2.2 a hf
    omega⟩

/-- The inverse part inserts an actual singleton cycle at its canonical boundary. -/
def insertMaximum (m : ℕ) (w : ResidualX m) : SourceMax m :=
  ⟨fixedInsert m w.1,
    (fixedInsert_perm m w.1).nodup_iff.mpr (List.nodup_cons.mpr ⟨w.2.2.1, w.2.1⟩),
    fixedInsert_isMaxFixed w.2.1 m w.2.2.1 w.2.2.2⟩

/-- A genuine, unconditional equivalence implementing the first of the three
    stages of the manuscript's global construction. -/
def maximumEraseEquiv (m : ℕ) : SourceMax m ≃ ResidualX m where
  toFun := eraseMaximum m
  invFun := insertMaximum m
  left_inv := by
    intro p
    apply Subtype.ext
    exact (fixedInsert_erase_eq_iff_hat_fixed p.2.1 p.2.2.1.1).mpr p.2.2.1.2
  right_inv := by
    intro w
    apply Subtype.ext
    exact erase_fixedInsert w.2.2.1

/-- Inserting a letter removed by a filter leaves the filtered word literally unchanged. -/
theorem filter_fixedInsert (Q : ℕ → Bool) (m : ℕ) (w : List ℕ) (hQ : Q m = false) :
    (fixedInsert m w).filter Q = w.filter Q := by
  induction w with
  | nil => simp [fixedInsert, hQ]
  | cons a w ih =>
      by_cases hma : m ≤ a
      · simp [fixedInsert, hma, hQ]
      · simp [fixedInsert, hma, List.filter_cons, ih]

/-- The first global stage preserves the entire source low subword, letter for letter. -/
theorem maximumEraseEquiv_preserves_low (m : ℕ) (p : SourceMax m) :
    ((maximumEraseEquiv m p).1).filter (fun a => decide (a < m)) =
      p.1.filter (fun a => decide (a < m)) := by
  have hrestore : fixedInsert m (p.1.erase m) = p.1 :=
    (fixedInsert_erase_eq_iff_hat_fixed p.2.1 p.2.2.1.1).mpr p.2.2.1.2
  have hf := filter_fixedInsert (fun a => decide (a < m)) m (p.1.erase m) (by simp)
  rw [hrestore] at hf
  exact hf.symm

end FixedPointTransfer

namespace FixedPointTransfer

/-- The first-stage equivalence also retains the exact finite label set. -/
theorem maximumEraseEquiv_perm (m : ℕ) (p : SourceMax m) (q : List ℕ)
    (hmq : m ∈ q) :
    ((maximumEraseEquiv m p).1).Perm (q.erase m) ↔ p.1.Perm q := by
  change (p.1.erase m).Perm (q.erase m) ↔ p.1.Perm q
  constructor
  · intro h
    exact (List.perm_cons_erase p.2.2.1.1).trans
      ((h.cons m).trans (List.perm_cons_erase hmq).symm)
  · intro h
    exact h.erase m

end FixedPointTransfer
