import FixedPointTransfer.GlobalConstruction

set_option autoImplicit false

namespace FixedPointTransfer

open D5.S3.Combinatorics.ArrowWilfDefs
open D5.S3.Combinatorics.ArrowWilfFixedInsertion

/-- Prefix strictly below the intended minimum fixed point. -/
def prefixBelow (b : ℕ) (w : List ℕ) : List ℕ :=
  w.takeWhile (fun a => decide (a < b))

theorem mem_prefixBelow_lt {a b : ℕ} {w : List ℕ} (ha : a ∈ prefixBelow b w) : a < b := by
  have hall : (prefixBelow b w).all (fun x => decide (x < b)) = true := List.all_takeWhile
  exact of_decide_eq_true ((List.all_eq_true.mp hall) a ha)

/-- Cutting at a value at least `b` does not change the next-higher test for `a<b`. -/
theorem nextHigher_prefixBelow_iff {a b : ℕ} (hab : a < b) (w : List ℕ) :
    nextHigher a (prefixBelow b w) ↔ nextHigher a w := by
  cases w with
  | nil => simp [prefixBelow]
  | cons x w =>
      by_cases hxb : x < b
      · simp [prefixBelow, hxb]
      · have hax : a < x := by omega
        simp [prefixBelow, hxb, hax]

/-- Singleton blocks below a threshold are decided entirely in the prefix
    before the first letter at least that threshold. -/
theorem singletonAt_prefixBelow_iff {a b : ℕ} (hab : a < b) (w : List ℕ) :
    singletonAt a (prefixBelow b w) ↔ singletonAt a w := by
  induction w with
  | nil => simp [prefixBelow]
  | cons x w ih =>
      by_cases hxb : x < b
      · have hprefixBelow : prefixBelow b (x :: w) = x :: prefixBelow b w := by simp [prefixBelow, hxb]
        rw [hprefixBelow, singletonAt_cons, singletonAt_cons]
        exact or_congr (and_congr Iff.rfl (nextHigher_prefixBelow_iff hab w))
          (and_congr Iff.rfl ih)
      · have hxa : x ≠ a := by omega
        have hnxa : ¬ x < a := by omega
        simp [prefixBelow, hxb, singletonAt_cons, hxa, hnxa]

/-- Words with an actual minimum Foata fixed point `b`. -/
def TargetMin (b : ℕ) := {p : List ℕ // p.Nodup ∧ IsMinFixed p b}

/-- Residual words after deleting the minimum fixed point; the initial low
    prefix has no singleton record blocks. -/
def ResidualY (b : ℕ) :=
  {w : List ℕ // w.Nodup ∧ b ∉ w ∧ ∀ a, ¬ singletonAt a (prefixBelow b w)}

/-- Insertion at the canonical boundary yields the stated minimum fixed point. -/
theorem fixedInsert_isMinFixed {w : List ℕ} (hw : w.Nodup) (b : ℕ)
    (hb : b ∉ w) (hprefix : ∀ a, ¬ singletonAt a (prefixBelow b w)) :
    IsMinFixed (fixedInsert b w) b := by
  have hperm := fixedInsert_perm b w
  have hnd : (fixedInsert b w).Nodup :=
    hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hb, hw⟩)
  refine ⟨(isFixed_iff_singletonAt hnd b).mpr (singletonAt_fixedInsert_self b hb), ?_⟩
  intro a ha
  by_contra hn
  have hab : a < b := by omega
  have hba : b ≠ a := by omega
  have habne : a ≠ b := Ne.symm hba
  have haw : a ∈ w := by
    have ha' := hperm.mem_iff.mp ha.1
    simpa [habne] using ha'
  have hsingle := (isFixed_iff_singletonAt hnd a).mp ha
  have hs := (singletonAt_fixedInsert_iff hw hb haw hba).mp hsingle
  exact hprefix a ((singletonAt_prefixBelow_iff hab w).mpr hs)

/-- Delete the actual minimum fixed point. -/
def eraseMinimum (b : ℕ) (p : TargetMin b) : ResidualY b :=
  ⟨p.1.erase b, p.2.1.erase b, p.2.1.not_mem_erase, by
    intro a hsingle
    have hab : a < b := mem_prefixBelow_lt (singletonAt_mem hsingle)
    have hs : singletonAt a (p.1.erase b) := (singletonAt_prefixBelow_iff hab _).mp hsingle
    have hamem : a ∈ p.1 := List.mem_of_mem_erase (singletonAt_mem hs)
    have hba : b ≠ a := by omega
    have hs' := (singletonAt_erase_iff p.2.1 p.2.2.1 hamem hba).mp hs
    have ha := (isFixed_iff_singletonAt p.2.1 a).mpr hs'
    have hle := p.2.2.2 a ha
    omega⟩

/-- Reinsert the minimum fixed point. -/
def insertMinimum (b : ℕ) (w : ResidualY b) : TargetMin b :=
  ⟨fixedInsert b w.1,
    (fixedInsert_perm b w.1).nodup_iff.mpr (List.nodup_cons.mpr ⟨w.2.2.1, w.2.1⟩),
    fixedInsert_isMinFixed w.2.1 b w.2.2.1 w.2.2.2⟩

/-- The third stage of the global construction is a genuine equivalence,
    proved from the canonical insertion and erasure operations. -/
def minimumEraseEquiv (b : ℕ) : TargetMin b ≃ ResidualY b where
  toFun := eraseMinimum b
  invFun := insertMinimum b
  left_inv := by
    intro p
    apply Subtype.ext
    exact (fixedInsert_erase_eq_iff_hat_fixed p.2.1 p.2.2.1.1).mpr p.2.2.1.2
  right_inv := by
    intro w
    apply Subtype.ext
    exact erase_fixedInsert w.2.2.1

/-- The minimum insertion stage preserves the entire high subword literally. -/
theorem minimumInsert_preserves_high (b : ℕ) (w : ResidualY b) :
    ((minimumEraseEquiv b).symm w).1.filter (fun a => decide (b < a)) =
      w.1.filter (fun a => decide (b < a)) := by
  exact filter_fixedInsert _ b w.1 (by simp)

end FixedPointTransfer

namespace FixedPointTransfer

/-- The third-stage equivalence retains the exact finite label set. -/
theorem minimumEraseEquiv_perm (b : ℕ) (p : TargetMin b) (q : List ℕ)
    (hbq : b ∈ q) :
    ((minimumEraseEquiv b p).1).Perm (q.erase b) ↔ p.1.Perm q := by
  change (p.1.erase b).Perm (q.erase b) ↔ p.1.Perm q
  constructor
  · intro h
    exact (List.perm_cons_erase p.2.2.1.1).trans
      ((h.cons b).trans (List.perm_cons_erase hbq).symm)
  · intro h
    exact h.erase b

end FixedPointTransfer
