import FixedPointTransfer.Defs
import D5.S3.Combinatorics.ArrowWilfFixedInsertion

set_option autoImplicit false

namespace FixedPointTransfer

open D5.S3.Combinatorics.ArrowWilfDefs
open D5.S3.Combinatorics.ArrowWilfCharacterization
open D5.S3.Combinatorics.ArrowWilfFixedInsertion

/-- The decomposition definition used by the local algorithm agrees with the
    already verified recursive syntax of singleton record blocks. -/
theorem singletonAt_iff_fixedSyntax (a : ℕ) (w : List ℕ) :
    singletonAt a w ↔ FixedSyntax a w := by
  induction w with
  | nil => simp [FixedSyntax]
  | cons x w ih =>
      cases w with
      | nil => simp [singletonAt_cons, FixedSyntax]
      | cons y w =>
          rw [singletonAt_cons]
          by_cases hxa : x = a
          · simp [hxa, FixedSyntax, nextHigher_cons]
          · simp [hxa, FixedSyntax, ih]

/-- The local algorithm's singleton notion is exactly a fixed point of the
    original inverse Foata transformation, on a duplicate-free word. -/
theorem singletonAt_iff_hat_fixed {p : List ℕ} (hp : p.Nodup) {a : ℕ}
    (ha : a ∈ p) : singletonAt a p ↔ hat p a = a := by
  rw [singletonAt_iff_fixedSyntax, fixedSyntax_iff_hat_fixed hp ha]

/-- A fixed point includes membership; `hat` alone also has values off its domain. -/
def IsFixed (p : List ℕ) (a : ℕ) : Prop := a ∈ p ∧ hat p a = a

/-- Original Foata fixed points and decomposition singleton blocks coincide. -/
theorem isFixed_iff_singletonAt {p : List ℕ} (hp : p.Nodup) (a : ℕ) :
    IsFixed p a ↔ singletonAt a p := by
  constructor
  · rintro ⟨ha, hfix⟩
    exact (singletonAt_iff_hat_fixed hp ha).mpr hfix
  · intro h
    exact ⟨singletonAt_mem h, (singletonAt_iff_hat_fixed hp (singletonAt_mem h)).mp h⟩

/-- A word has no increasing pair (empty and singleton words are included). -/
def Decreasing (w : List ℕ) : Prop :=
  ∀ a b : ℕ, a < b → ¬ [a, b].Sublist w

/-- This formulation also records that the extremal point actually occurs. -/
def IsMaxFixed (p : List ℕ) (m : ℕ) : Prop :=
  IsFixed p m ∧ ∀ f, IsFixed p f → f ≤ m

def IsMinFixed (p : List ℕ) (b : ℕ) : Prop :=
  IsFixed p b ∧ ∀ f, IsFixed p f → b ≤ f

/-- Filtering retains precisely those ordered pairs whose letters satisfy the predicate. -/
theorem pair_sublist_filter_iff (p : List ℕ) (Q : ℕ → Bool) (a b : ℕ) :
    [a, b].Sublist (p.filter Q) ↔ [a, b].Sublist p ∧ Q a = true ∧ Q b = true := by
  constructor
  · intro h
    refine ⟨h.trans List.filter_sublist, ?_, ?_⟩
    · exact (List.mem_filter.mp (h.subset (by simp))).2
    · exact (List.mem_filter.mp (h.subset (by simp))).2
  · rintro ⟨h, ha, hb⟩
    simpa [ha, hb] using h.filter Q

/-- Lemma 1 in the local proof, now connected to the original arrow-pattern definition. -/
theorem avoids_twelve_iff_below_max {p : List ℕ} {m : ℕ}
    (hmax : IsMaxFixed p m) :
    (¬ Contains [1, 2] [(3, 3)] 3 p) ↔
      Decreasing (p.filter (fun a => decide (a < m))) := by
  rw [contains_twelve_iff]
  constructor
  · intro h a b hab hsub
    rcases (pair_sublist_filter_iff p _ a b).mp hsub with ⟨hsub, ha, hb⟩
    have hbm : b < m := of_decide_eq_true hb
    exact h ⟨a, b, m, hab, hbm, hsub.subset (by simp),
      hsub.subset (by simp), hmax.1.1, hsub, hmax.1.2⟩
  · intro h hcontains
    rcases hcontains with ⟨a, b, f, hab, hbf, ha, hb, hf, hsub, hfix⟩
    have hfm := hmax.2 f ⟨hf, hfix⟩
    apply h a b hab
    apply (pair_sublist_filter_iff p _ a b).mpr
    exact ⟨hsub, by simp; omega, by simp; omega⟩

/-- The analogous minimum fixed-point characterization for `(23;1→1)`. -/
theorem avoids_twenty_three_iff_above_min {p : List ℕ} {b : ℕ}
    (hmin : IsMinFixed p b) :
    (¬ Contains [2, 3] [(1, 1)] 3 p) ↔
      Decreasing (p.filter (fun a => decide (b < a))) := by
  rw [contains_twenty_three_iff]
  constructor
  · intro h a c hac hsub
    rcases (pair_sublist_filter_iff p _ a c).mp hsub with ⟨hsub, ha, hc⟩
    have hba : b < a := of_decide_eq_true ha
    exact h ⟨b, a, c, hba, hac, hmin.1.1, hsub.subset (by simp),
      hsub.subset (by simp), hsub, hmin.1.2⟩
  · intro h hcontains
    rcases hcontains with ⟨f, a, c, hfa, hac, hf, ha, hc, hsub, hfix⟩
    have hbf := hmin.2 f ⟨hf, hfix⟩
    apply h a c hac
    apply (pair_sublist_filter_iff p _ a c).mpr
    exact ⟨hsub, by simp; omega, by simp; omega⟩

/-- Fixed-point-free words automatically avoid the first original arrow pattern. -/
theorem avoids_twelve_of_no_fixed {p : List ℕ}
    (h : ∀ f, ¬ IsFixed p f) : ¬ Contains [1, 2] [(3, 3)] 3 p := by
  rw [contains_twelve_iff]
  rintro ⟨a, b, f, _, _, _, _, hf, _, hfix⟩
  exact h f ⟨hf, hfix⟩

/-- Fixed-point-free words automatically avoid the second original arrow pattern. -/
theorem avoids_twenty_three_of_no_fixed {p : List ℕ}
    (h : ∀ f, ¬ IsFixed p f) : ¬ Contains [2, 3] [(1, 1)] 3 p := by
  rw [contains_twenty_three_iff]
  rintro ⟨f, a, b, _, _, hf, _, _, _, hfix⟩
  exact h f ⟨hf, hfix⟩

end FixedPointTransfer

namespace FixedPointTransfer

open D5.S3.Combinatorics.ArrowWilfDefs
open D5.S3.Combinatorics.ArrowWilfFixedInsertion

/-- Insertion of a fresh singleton preserves all old singleton decisions.
    This is the original Foata theorem transported to the local API. -/
theorem singletonAt_fixedInsert_iff {p : List ℕ} (hp : p.Nodup) {f g : ℕ}
    (hf : f ∉ p) (hg : g ∈ p) (hfg : f ≠ g) :
    singletonAt g (fixedInsert f p) ↔ singletonAt g p := by
  have hperm := fixedInsert_perm f p
  have hnodup : (fixedInsert f p).Nodup :=
    hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hf, hp⟩)
  have hg' : g ∈ fixedInsert f p := hperm.mem_iff.mpr (by simp [hg])
  rw [singletonAt_iff_hat_fixed hnodup hg', singletonAt_iff_hat_fixed hp hg]
  exact hat_fixed_fixedInsert_iff hp hf hg hfg

end FixedPointTransfer

namespace FixedPointTransfer

open D5.S3.Combinatorics.ArrowWilfDefs
open D5.S3.Combinatorics.ArrowWilfFixedInsertion

/-- The inserted fresh letter is indeed a singleton record block. -/
theorem singletonAt_fixedInsert_self (f : ℕ) {p : List ℕ} (hf : f ∉ p) :
    singletonAt f (fixedInsert f p) := by
  induction p with
  | nil => simp [fixedInsert, singletonAt_cons]
  | cons a p ih =>
      have hfa : f ≠ a := by intro heq; exact hf (by simp [heq])
      have hfp : f ∉ p := by intro h; exact hf (by simp [h])
      by_cases hle : f ≤ a
      · have hlt : f < a := by omega
        simp [fixedInsert, hle, singletonAt_cons, hlt]
      · rw [fixedInsert, if_neg hle, singletonAt_cons]
        exact Or.inr ⟨by omega, ih hfp⟩

/-- The final insertion step in the manuscript produces the claimed maximum
    fixed point, from exactly the local `X` condition on the residual word. -/
theorem fixedInsert_isMaxFixed {p : List ℕ} (hp : p.Nodup) (m : ℕ)
    (hm : m ∉ p) (hhigh : ∀ a, m < a → ¬ singletonAt a p) :
    IsMaxFixed (fixedInsert m p) m := by
  have hperm := fixedInsert_perm m p
  have hnodup : (fixedInsert m p).Nodup :=
    hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hm, hp⟩)
  refine ⟨(isFixed_iff_singletonAt hnodup m).mpr (singletonAt_fixedInsert_self m hm), ?_⟩
  intro f hf
  by_contra hn
  have hmf : m < f := by omega
  have hne : m ≠ f := by omega
  have hfm : f ≠ m := Ne.symm hne
  have hmem : f ∈ p := by
    have hmem' := hperm.mem_iff.mp hf.1
    simpa [hfm] using hmem'
  have hsingle := (isFixed_iff_singletonAt hnodup f).mp hf
  have hsingle' := (singletonAt_fixedInsert_iff hp hm hmem hne).mp hsingle
  exact hhigh f hmf hsingle'

end FixedPointTransfer

namespace FixedPointTransfer

/-- A nonempty subset of the letters of a finite word has a greatest letter. -/
theorem exists_max_letter (P : ℕ → Prop) (w : List ℕ)
    (h : ∃ a ∈ w, P a) :
    ∃ m ∈ w, P m ∧ ∀ a ∈ w, P a → a ≤ m := by
  classical
  induction w with
  | nil => simp at h
  | cons x w ih =>
      by_cases htail : ∃ a ∈ w, P a
      · obtain ⟨m, hm, hPm, hmax⟩ := ih htail
        by_cases hx : P x ∧ m < x
        · refine ⟨x, by simp, hx.1, ?_⟩
          intro a ha hPa
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax a ha hPa) (by omega)
        · refine ⟨m, by simp [hm], hPm, ?_⟩
          intro a ha hPa
          rcases List.mem_cons.mp ha with rfl | ha
          · have hnot : ¬ m < a := fun hma => hx ⟨hPa, hma⟩
            omega
          · exact hmax a ha hPa
      · obtain ⟨a, ha, hPa⟩ := h
        have hax : a = x := by
          rcases List.mem_cons.mp ha with hax | ha
          · exact hax
          · exact (htail ⟨a, ha, hPa⟩).elim
        subst a
        refine ⟨x, by simp, hPa, ?_⟩
        intro a ha hPa
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Nat.le_refl _
        · exact (htail ⟨a, ha, hPa⟩).elim

/-- A nonempty subset of the letters of a finite word has a least letter. -/
theorem exists_min_letter (P : ℕ → Prop) (w : List ℕ)
    (h : ∃ a ∈ w, P a) :
    ∃ m ∈ w, P m ∧ ∀ a ∈ w, P a → m ≤ a := by
  classical
  induction w with
  | nil => simp at h
  | cons x w ih =>
      by_cases htail : ∃ a ∈ w, P a
      · obtain ⟨m, hm, hPm, hmin⟩ := ih htail
        by_cases hx : P x ∧ x < m
        · refine ⟨x, by simp, hx.1, ?_⟩
          intro a ha hPa
          rcases List.mem_cons.mp ha with rfl | ha
          · exact Nat.le_refl _
          · exact Nat.le_trans (by omega) (hmin a ha hPa)
        · refine ⟨m, by simp [hm], hPm, ?_⟩
          intro a ha hPa
          rcases List.mem_cons.mp ha with rfl | ha
          · have hnot : ¬ a < m := fun ham => hx ⟨hPa, ham⟩
            omega
          · exact hmin a ha hPa
      · obtain ⟨a, ha, hPa⟩ := h
        have hax : a = x := by
          rcases List.mem_cons.mp ha with hax | ha
          · exact hax
          · exact (htail ⟨a, ha, hPa⟩).elim
        subst a
        refine ⟨x, by simp, hPa, ?_⟩
        intro a ha hPa
        rcases List.mem_cons.mp ha with rfl | ha
        · exact Nat.le_refl _
        · exact (htail ⟨a, ha, hPa⟩).elim

/-- Maximum fixed points exist whenever the word has a fixed point. -/
theorem exists_max_fixed {p : List ℕ} (h : ∃ a, IsFixed p a) :
    ∃ m, IsMaxFixed p m := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨m, hm, hfix, hmax⟩ := exists_max_letter (IsFixed p) p ⟨a, ha.1, ha⟩
  exact ⟨m, hfix, fun f hf => hmax f hf.1 hf⟩

/-- Minimum fixed points exist whenever the word has a fixed point. -/
theorem exists_min_fixed {p : List ℕ} (h : ∃ a, IsFixed p a) :
    ∃ m, IsMinFixed p m := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨m, hm, hfix, hmin⟩ := exists_min_letter (IsFixed p) p ⟨a, ha.1, ha⟩
  exact ⟨m, hfix, fun f hf => hmin f hf.1 hf⟩

end FixedPointTransfer
