import FixedPointTransfer.Local
import FixedPointTransfer.MinimumConstruction
import FixedPointTransfer.Translation
import Mathlib.Data.List.Range
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace FixedPointTransfer

def pivot (n m : ℕ) : ℕ := n + 1 - m

def relabel (n m x : ℕ) : ℕ :=
  if x < m then pivot n m + x else x - m

def admissible (n m x : ℕ) : Prop := 1 ≤ x ∧ x ≤ n ∧ x ≠ m

def labels (n m : ℕ) : List ℕ := (List.range' 1 n).erase m

theorem pivot_valid {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    1 ≤ pivot n m ∧ pivot n m ≤ n := by
  unfold pivot
  omega

theorem pivot_invol {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    pivot n (pivot n m) = m := by
  unfold pivot
  omega

theorem mem_labels_iff {n m x : ℕ} :
    x ∈ labels n m ↔ admissible n m x := by
  rw [labels, (List.nodup_range' (s := 1) (n := n)).mem_erase_iff]
  simp only [List.mem_range'_1]
  unfold admissible
  omega

theorem labels_nodup (n m : ℕ) : (labels n m).Nodup :=
  (List.nodup_range' (s := 1) (n := n)).erase m

theorem relabel_valid {n m x : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hx : admissible n m x) : admissible n (pivot n m) (relabel n m x) := by
  unfold admissible at *
  unfold relabel pivot
  split_ifs <;> omega

theorem relabel_roundtrip {n m x : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hx : admissible n m x) :
    relabel n (pivot n m) (relabel n m x) = x := by
  unfold admissible at hx
  unfold relabel pivot
  split_ifs <;> omega

theorem relabel_lt_pivot_iff {n m x : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hx : admissible n m x) : relabel n m x < pivot n m ↔ m ≤ x := by
  unfold admissible at hx
  unfold relabel pivot
  split_ifs <;> omega

theorem pivot_lt_relabel_iff {n m x : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hx : admissible n m x) : pivot n m < relabel n m x ↔ x < m := by
  unfold admissible at hx
  unfold relabel pivot
  split_ifs <;> omega

theorem map_relabel_roundtrip {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (w : List ℕ) (hw : ∀ x ∈ w, admissible n m x) :
    (w.map (relabel n m)).map (relabel n (pivot n m)) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := hw x (by simp)
    have ht : ∀ y ∈ w, admissible n m y := fun y hy => hw y (by simp [hy])
    simpa [relabel_roundtrip hm1 hmn hx] using congrArg
      (List.cons x) (ih ht)

theorem map_relabel_nodup {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {w : List ℕ} (hn : w.Nodup) (hw : ∀ x ∈ w, admissible n m x) :
    (w.map (relabel n m)).Nodup := by
  have h : ((w.map (relabel n m)).map (relabel n (pivot n m))).Nodup := by
    rw [map_relabel_roundtrip hm1 hmn w hw]
    exact hn
  exact h.of_map

theorem valid_of_perm_labels {n m : ℕ} {w : List ℕ} (hw : w.Perm (labels n m)) :
    ∀ x ∈ w, admissible n m x :=
  fun x hx => mem_labels_iff.mp (hw.mem_iff.mp hx)

theorem map_relabel_perm {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {w : List ℕ} (hw : w.Perm (labels n m)) :
    (w.map (relabel n m)).Perm (labels n (pivot n m)) := by
  have hvalid := valid_of_perm_labels hw
  have hn := hw.nodup_iff.mpr (labels_nodup n m)
  apply (List.perm_ext_iff_of_nodup
    (map_relabel_nodup hm1 hmn hn hvalid) (labels_nodup n (pivot n m))).mpr
  intro y
  constructor
  · intro hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact mem_labels_iff.mpr (relabel_valid hm1 hmn (hvalid x hx))
  · intro hy
    have hyvalid := mem_labels_iff.mp hy
    have hb := pivot_valid hm1 hmn
    have hxvalid := relabel_valid hb.1 hb.2 hyvalid
    have hback := relabel_roundtrip hb.1 hb.2 hyvalid
    have hpp := pivot_invol hm1 hmn
    rw [hpp] at hxvalid hback
    exact List.mem_map.mpr ⟨relabel n (pivot n m) y,
      hw.mem_iff.mpr (mem_labels_iff.mpr hxvalid), hback⟩

theorem prefix_relabel {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (w : List ℕ) (hw : ∀ x ∈ w, admissible n m x) :
    prefixBelow (pivot n m) (w.map (relabel n m)) =
      (front (m ≤ ·) w).map (fun x => x - m) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := hw x (by simp)
    have ht : ∀ y ∈ w, admissible n m y := fun y hy => hw y (by simp [hy])
    have hpred := relabel_lt_pivot_iff hm1 hmn hx
    by_cases hmx : m ≤ x
    · have hrx : relabel n m x < pivot n m := hpred.mpr hmx
      have hnot : ¬ x < m := Nat.not_lt_of_ge hmx
      have hstep : prefixBelow (pivot n m) (relabel n m x :: w.map (relabel n m)) =
          relabel n m x :: prefixBelow (pivot n m) (w.map (relabel n m)) := by
        simp [prefixBelow, hrx]
      rw [List.map_cons, hstep]
      simp only [front, if_pos hmx, List.map_cons]
      rw [ih ht]
      simp [relabel, hnot]
    · have hrx : ¬ relabel n m x < pivot n m := by
        intro h
        exact hmx (hpred.mp h)
      simp [prefixBelow, front, hmx, hrx]

theorem relabelY_iff {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (w : List ℕ) (hw : ∀ x ∈ w, admissible n m x) :
    (∀ a, ¬ singletonAt a (prefixBelow (pivot n m) (w.map (relabel n m)))) ↔
      LocalY m w := by
  rw [prefix_relabel hm1 hmn w hw]
  exact noSingleton_map_sub_iff (front (m ≤ ·) w) m (front_all (m ≤ ·) w)

theorem relabel_high_subword {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (w : List ℕ) (hw : ∀ x ∈ w, admissible n m x) :
    (w.map (relabel n m)).filter (fun x => decide (pivot n m < x)) =
      (w.filter (fun x => decide (x < m))).map (fun x => x + pivot n m) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := hw x (by simp)
    have ht : ∀ y ∈ w, admissible n m y := fun y hy => hw y (by simp [hy])
    have hp := pivot_lt_relabel_iff hm1 hmn hx
    by_cases hxm : x < m
    · have hrx := hp.mpr hxm
      have hstep : (relabel n m x :: w.map (relabel n m)).filter
          (fun y => decide (pivot n m < y)) =
          relabel n m x :: (w.map (relabel n m)).filter
            (fun y => decide (pivot n m < y)) := by simp [hrx]
      rw [List.map_cons, hstep]
      have hsource : (x :: w).filter (fun y => decide (y < m)) =
          x :: w.filter (fun y => decide (y < m)) := by simp [hxm]
      rw [hsource, List.map_cons, ih ht]
      simp [relabel, hxm, Nat.add_comm]
    · have hrx : ¬ pivot n m < relabel n m x := by
        intro h
        exact hxm (hp.mp h)
      simp [hxm, hrx, ih ht]

def YLabels (n m : ℕ) := {w : YWord m // w.val.Perm (labels n m)}
def MinResidualLabels (n b : ℕ) := {w : ResidualY b // w.val.Perm (labels n b)}

def relabelYForward (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (w : YLabels n m) : MinResidualLabels n (pivot n m) := by
  let v := w.val.val.map (relabel n m)
  have hvperm : v.Perm (labels n (pivot n m)) := map_relabel_perm hm1 hmn w.property
  have hvnd := hvperm.nodup_iff.mpr (labels_nodup n (pivot n m))
  have hnot : pivot n m ∉ v := by
    intro h
    exact (valid_of_perm_labels hvperm _ h).2.2 rfl
  have hy := (relabelY_iff hm1 hmn w.val.val (valid_of_perm_labels w.property)).mpr
    w.val.property.2
  exact ⟨⟨v, hvnd, hnot, hy⟩, hvperm⟩

def relabelYBackward (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (w : MinResidualLabels n (pivot n m)) : YLabels n m := by
  let b := pivot n m
  let v := w.val.val.map (relabel n b)
  have hb := pivot_valid hm1 hmn
  have hpp := pivot_invol hm1 hmn
  have hvperm : v.Perm (labels n m) := by
    simpa [v, b, hpp] using map_relabel_perm hb.1 hb.2 w.property
  have hvnd := hvperm.nodup_iff.mpr (labels_nodup n m)
  have hback : v.map (relabel n m) = w.val.val := by
    simpa [v, b, hpp] using
      map_relabel_roundtrip hb.1 hb.2 w.val.val (valid_of_perm_labels w.property)
  have hy : LocalY m v := by
    apply (relabelY_iff hm1 hmn v (valid_of_perm_labels hvperm)).mp
    rw [hback]
    exact w.val.property.2.2
  exact ⟨⟨v, hvnd, hy⟩, hvperm⟩

def relabelYEquiv (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    YLabels n m ≃ MinResidualLabels n (pivot n m) where
  toFun := relabelYForward n m hm1 hmn
  invFun := relabelYBackward n m hm1 hmn
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_relabel_roundtrip hm1 hmn w.val.val (valid_of_perm_labels w.property)
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change (w.val.val.map (relabel n (pivot n m))).map (relabel n m) = w.val.val
    have hb := pivot_valid hm1 hmn
    simpa only [pivot_invol hm1 hmn] using
      map_relabel_roundtrip hb.1 hb.2 w.val.val (valid_of_perm_labels w.property)

theorem relabelYEquiv_high_subword (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (w : YLabels n m) :
    ((relabelYEquiv n m hm1 hmn w).val.val).filter
      (fun x => decide (pivot n m < x)) =
      (w.val.val.filter (fun x => decide (x < m))).map (fun x => pivot n m + x) := by
  change (w.val.val.map (relabel n m)).filter (fun x => decide (pivot n m < x)) =
    (w.val.val.filter (fun x => decide (x < m))).map (fun x => pivot n m + x)
  simpa only [Nat.add_comm] using
    relabel_high_subword hm1 hmn w.val.val (valid_of_perm_labels w.property)

#print axioms relabelYEquiv

end FixedPointTransfer

