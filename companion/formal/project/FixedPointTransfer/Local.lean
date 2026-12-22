import FixedPointTransfer.LocalList
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

namespace FixedPointTransfer

/-- The longest initial segment satisfying `p`. -/
def front (p : ℕ → Prop) [DecidablePred p] : List ℕ → List ℕ
  | [] => []
  | x :: w => if p x then x :: front p w else []

/-- The suffix after the longest initial segment satisfying `p`. -/
def back (p : ℕ → Prop) [DecidablePred p] : List ℕ → List ℕ
  | [] => []
  | x :: w => if p x then back p w else x :: w

theorem front_back (p : ℕ → Prop) [DecidablePred p] (w : List ℕ) :
    front p w ++ back p w = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases h : p x <;> simp [front, back, h, ih]

theorem front_all (p : ℕ → Prop) [DecidablePred p] (w : List ℕ) :
    ∀ x ∈ front p w, p x := by
  induction w with
  | nil => simp [front]
  | cons x w ih =>
    by_cases h : p x
    · simp only [front, if_pos h, List.mem_cons]
      intro y hy
      rcases hy with rfl | hy
      · exact h
      · exact ih y hy
    · simp [front, h]

theorem back_head (p : ℕ → Prop) [DecidablePred p] (w : List ℕ) :
    ∀ x tail, back p w = x :: tail → ¬ p x := by
  induction w with
  | nil => intro x tail h; cases h
  | cons y w ih =>
    by_cases h : p y
    · simpa [back, h] using ih
    · intro x tail heq
      simp only [back, if_neg h, List.cons.injEq] at heq
      exact heq.1 ▸ h

theorem front_of_split (p : ℕ → Prop) [DecidablePred p] (P V : List ℕ)
    (hP : ∀ x ∈ P, p x) (hV : ∀ x tail, V = x :: tail → ¬ p x) :
    front p (P ++ V) = P := by
  induction P with
  | nil =>
    cases V with
    | nil => rfl
    | cons x V => simp [front, hV x V rfl]
  | cons x P ih =>
    have hx := hP x (by simp)
    simp only [List.cons_append, front, if_pos hx]
    exact congrArg (List.cons x) (ih (fun y hy => hP y (by simp [hy])))

/-- The source condition: no high-valued singleton record block. -/
def LocalX (c : ℕ) (w : List ℕ) : Prop :=
  ∀ a, c ≤ a → ¬ singletonAt a w

/-- The target condition: the high prefix before the first low letter has no singleton. -/
def LocalY (c : ℕ) (w : List ℕ) : Prop :=
  ∀ a, ¬ singletonAt a (front (c ≤ ·) w)

/-- A normalized nonidentity move. The source is `P a T R`, the target `P T a R`.
    Every field is a directly checkable order, block, or membership condition. -/
structure Move (c : ℕ) (P : List ℕ) (a : ℕ) (T R : List ℕ) : Prop where
  highP : ∀ x ∈ P, c ≤ x
  smallP : ∀ x ∈ P, x < a
  noUnitP : ∀ x, ¬ singletonAt x P
  highA : c ≤ a
  lowT : ∃ t ts, T = t :: ts ∧ t < c
  smallT : ∀ x ∈ T, x < a
  nextR : nextHigher a R
  noHighR : LocalX c R

/-- Every singleton in a nonempty suffix starting above `a` is above `a`. -/
theorem singleton_gt_of_nextHigher {a x : ℕ} {R : List ℕ}
    (hR : nextHigher a R) (hx : singletonAt x R) : a < x := by
  cases R with
  | nil => exact False.elim (singletonAt_nil x hx)
  | cons b R =>
    have hab : a < b := (nextHigher_cons a b R).mp hR
    rcases (singletonAt_cons x b R).mp hx with h | h
    · exact h.1 ▸ hab
    · exact Nat.lt_trans hab h.1

/-- The nontrivial source has exactly the singleton blocks of `P` and `R`. -/
theorem Move.source_singletons {c a x : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    singletonAt x (P ++ a :: (T ++ R)) ↔ singletonAt x P ∨ singletonAt x R := by
  rcases Nat.lt_trichotomy x a with hxa | heq | hax
  · rw [singletonAt_barrier P (T ++ R) hxa]
    constructor
    · exact Or.inl
    · rintro (hx | hx)
      · exact hx
      · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hxa) (singleton_gt_of_nextHigher h.nextR hx))
  · subst x
    have hPa : ∀ y ∈ P, y < a := h.smallP
    rw [singletonAt_append_of_all_lt P (a :: (T ++ R)) hPa]
    rcases h.lowT with ⟨t, ts, rfl, htc⟩
    have hta := h.smallT t (by simp)
    simp only [singletonAt_cons, List.cons_append, nextHigher_cons]
    constructor
    · rintro (⟨_, ha⟩ | ⟨ha, _⟩)
      · exact False.elim (Nat.lt_asymm hta ha)
      · exact False.elim (Nat.lt_irrefl a ha)
    · rintro (ha | ha)
      · exact False.elim (h.noUnitP a ha)
      · exact False.elim (Nat.lt_irrefl a (singleton_gt_of_nextHigher h.nextR ha))
  · have hPx : ∀ y ∈ P, y < x := fun y hy => Nat.lt_trans (h.smallP y hy) hax
    have hTx : ∀ y ∈ T, y < x := fun y hy => Nat.lt_trans (h.smallT y hy) hax
    rw [singletonAt_append_of_all_lt P (a :: (T ++ R)) hPx]
    have hcons : singletonAt x (a :: (T ++ R)) ↔ singletonAt x (T ++ R) := by
      rw [singletonAt_cons]
      simp [Nat.ne_of_lt hax, hax]
    rw [hcons, singletonAt_append_of_all_lt T R hTx]
    constructor
    · exact Or.inr
    · rintro (hx | hx)
      · exact False.elim (h.noUnitP x hx)
      · exact hx

/-- The move creates the singleton `a`; all other new singletons are smaller. -/
theorem Move.target_singletons {c a x : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    singletonAt x (P ++ T ++ a :: R) ↔
      singletonAt x (P ++ T) ∨ x = a ∨ singletonAt x R := by
  rcases Nat.lt_trichotomy x a with hxa | heq | hax
  · rw [singletonAt_barrier (P ++ T) R hxa]
    constructor
    · exact Or.inl
    · rintro (hx | rfl | hx)
      · exact hx
      · exact False.elim (Nat.lt_irrefl _ hxa)
      · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hxa) (singleton_gt_of_nextHigher h.nextR hx))
  · subst x
    have hall : ∀ y ∈ P ++ T, y < a := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact h.smallP y hy
      · exact h.smallT y hy
    rw [singletonAt_append_of_all_lt (P ++ T) (a :: R) hall]
    simp [singletonAt_cons, h.nextR]
  · have hall : ∀ y ∈ P ++ T, y < x := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Nat.lt_trans (h.smallP y hy) hax
      · exact Nat.lt_trans (h.smallT y hy) hax
    rw [singletonAt_append_of_all_lt (P ++ T) (a :: R) hall, singletonAt_cons]
    constructor
    · rintro (⟨ha, _⟩ | ⟨_, hx⟩)
      · exact False.elim (Nat.ne_of_lt hax ha)
      · exact Or.inr (Or.inr hx)
    · rintro (hx | ha | hx)
      · have hxmem := singletonAt_mem hx
        exact False.elim (Nat.lt_irrefl x (hall x hxmem))
      · exact False.elim (Nat.ne_of_lt hax ha.symm)
      · exact Or.inr ⟨hax, hx⟩

theorem Move.source_X {c a : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    LocalX c (P ++ a :: (T ++ R)) := by
  intro x hx hunit
  rcases h.source_singletons.mp hunit with hP | hR
  · exact h.noUnitP x hP
  · exact h.noHighR x hx hR

theorem Move.target_Y {c a : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    LocalY c (P ++ T ++ a :: R) := by
  have hV : ∀ x tail, T ++ a :: R = x :: tail → ¬ c ≤ x := by
    rcases h.lowT with ⟨t, ts, rfl, htc⟩
    intro x tail heq
    have ht : t = x := (List.cons.inj heq).1
    exact ht ▸ Nat.not_le.mpr htc
  have hp := front_of_split (c ≤ ·) P (T ++ a :: R) h.highP hV
  simpa only [LocalY, List.append_assoc, hp] using h.noUnitP

theorem Move.target_pivot {c a : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    singletonAt a (P ++ T ++ a :: R) :=
  h.target_singletons.mpr (Or.inr (Or.inl rfl))

theorem Move.target_greatest {c a x : ℕ} {P T R : List ℕ} (h : Move c P a T R)
    (hx : c ≤ x) (hu : singletonAt x (P ++ T ++ a :: R)) : x ≤ a := by
  rcases h.target_singletons.mp hu with hPT | rfl | hR
  · have hxmem := singletonAt_mem hPT
    rcases List.mem_append.mp hxmem with hP | hT
    · exact Nat.le_of_lt (h.smallP x hP)
    · exact Nat.le_of_lt (h.smallT x hT)
  · exact Nat.le_refl _
  · exact False.elim (h.noHighR x hx hR)


theorem front_mem (p : ℕ → Prop) [DecidablePred p] {w : List ℕ} {x : ℕ}
    (hx : x ∈ front p w) : x ∈ w := by
  rw [← front_back p w]
  exact List.mem_append_left _ hx

theorem back_mem (p : ℕ → Prop) [DecidablePred p] {w : List ℕ} {x : ℕ}
    (hx : x ∈ back p w) : x ∈ w := by
  rw [← front_back p w]
  exact List.mem_append_right _ hx

theorem front_append_of_all (p : ℕ → Prop) [DecidablePred p] (A B : List ℕ)
    (hA : ∀ x ∈ A, p x) : front p (A ++ B) = A ++ front p B := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    have hx := hA x (by simp)
    simp only [List.cons_append, front, if_pos hx]
    exact congrArg (List.cons x) (ih (fun y hy => hA y (by simp [hy])))

theorem nextHigher_front (p : ℕ → Prop) [DecidablePred p] {a : ℕ} {R : List ℕ}
    (hR : nextHigher a R) : nextHigher a (front p R) := by
  cases R with
  | nil => exact nextHigher_nil _
  | cons x R =>
    by_cases hx : p x
    · simpa [front, hx] using hR
    · simp [front, hx]

/-- Extract the actual single-letter move from every source outside the identity branch. -/
theorem exists_move_from_X {c : ℕ} {w : List ℕ} (hn : w.Nodup)
    (hX : LocalX c w) (hnotY : ¬ LocalY c w) :
    ∃ P a T R, w = P ++ a :: (T ++ R) ∧ Move c P a T R := by
  classical
  let U := front (c ≤ ·) w
  let V := back (c ≤ ·) w
  have hUV : U ++ V = w := front_back _ _
  have hUhigh : ∀ x ∈ U, c ≤ x := front_all _ _
  have hVhead : ∀ t ts, V = t :: ts → t < c := by
    intro t ts heq
    exact Nat.lt_of_not_ge (back_head (c ≤ ·) w t ts heq)
  have hex : ∃ a, singletonAt a U := by
    apply Classical.byContradiction
    intro hnone
    apply hnotY
    intro a ha
    exact hnone ⟨a, ha⟩
  rcases hex with ⟨a, haU⟩
  have hca : c ≤ a := hUhigh a (singletonAt_mem haU)
  rcases haU with ⟨P, Q, hUPQ, hPa, hQa⟩
  have hQnil : Q = [] := by
    apply Classical.byContradiction
    intro hQ
    have hQVa : nextHigher a (Q ++ V) := by
      cases Q with
      | nil => exact False.elim (hQ rfl)
      | cons q Q => simpa using hQa
    apply hX a hca
    refine ⟨P, Q ++ V, ?_, hPa, hQVa⟩
    rw [← hUV, hUPQ]
    simp [List.append_assoc]
  subst Q
  have hw : w = P ++ a :: V := by
    rw [← hUV, hUPQ]
    simp [List.append_assoc]
  have hPhigh : ∀ x ∈ P, c ≤ x := by
    intro x hx
    apply hUhigh x
    rw [hUPQ]
    exact List.mem_append_left _ hx
  have hPnone : ∀ x, ¬ singletonAt x P := by
    intro x hx
    have hxP := singletonAt_mem hx
    have hxa := hPa x hxP
    apply hX x (hPhigh x hxP)
    rw [hw, singletonAt_barrier P V hxa]
    exact hx
  have haV : a ∉ V := by
    have hnv : (P ++ a :: V).Nodup := hw ▸ hn
    exact (List.nodup_cons.mp (List.nodup_append.mp hnv).2.1).1
  have hVne : V ≠ [] := by
    intro hnil
    apply hX a hca
    refine ⟨P, [], ?_, hPa, nextHigher_nil a⟩
    simpa [hnil] using hw
  cases heqV : V with
  | nil => exact False.elim (hVne heqV)
  | cons t ts =>
    have htc := hVhead t ts heqV
    rw [heqV] at hw haV
    have hta : t < a := Nat.lt_of_lt_of_le htc hca
    let T := front (· < a) (t :: ts)
    let R := back (· < a) (t :: ts)
    have hTR : T ++ R = t :: ts := front_back _ _
    have hTsmall : ∀ x ∈ T, x < a := front_all _ _
    have hRnext : nextHigher a R := by
      intro r rs heq
      have hnot : ¬ r < a := back_head (· < a) (t :: ts) r rs heq
      have hrmem : r ∈ t :: ts := back_mem (· < a) (by change r ∈ R; rw [heq]; simp)
      have hrne : r ≠ a := by
        intro hra
        exact haV (hra ▸ hrmem)
      exact Nat.lt_of_le_of_ne (Nat.le_of_not_gt hnot) (Ne.symm hrne)
    have hRnone : LocalX c R := by
      intro x hcx hx
      have hax := singleton_gt_of_nextHigher hRnext hx
      have hprefix : ∀ y ∈ P ++ a :: T, y < x := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact Nat.lt_trans (hPa y hy) hax
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact hax
          · exact Nat.lt_trans (hTsmall y hy) hax
      apply hX x hcx
      have hw' : w = (P ++ a :: T) ++ R := by
        rw [hw, ← hTR]
        simp [List.append_assoc]
      rw [hw', singletonAt_append_of_all_lt (P ++ a :: T) R hprefix]
      exact hx
    refine ⟨P, a, T, R, ?_, ?_⟩
    · rw [hw, hTR]
    · exact ⟨hPhigh, hPa, hPnone, hca,
        ⟨t, front (· < a) ts, by simp [T, front, hta], htc⟩,
        hTsmall, hRnext, hRnone⟩

/-- Every nonempty predicate-restricted finite list has a greatest qualifying value. -/
theorem exists_greatest_in_list (p : ℕ → Prop) (w : List ℕ)
    (hex : ∃ a ∈ w, p a) :
    ∃ a ∈ w, p a ∧ ∀ b ∈ w, p b → b ≤ a := by
  classical
  induction w with
  | nil => simpa using hex
  | cons x w ih =>
    by_cases ht : ∃ a ∈ w, p a
    · obtain ⟨a, ha, hpa, hmax⟩ := ih ht
      by_cases hpx : p x
      · by_cases hax : a ≤ x
        · refine ⟨x, by simp, hpx, ?_⟩
          intro b hb hpb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax b hb hpb) hax
        · refine ⟨a, by simp [ha], hpa, ?_⟩
          intro b hb hpb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Nat.le_of_lt (Nat.lt_of_not_ge hax)
          · exact hmax b hb hpb
      · refine ⟨a, by simp [ha], hpa, ?_⟩
        intro b hb hpb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact False.elim (hpx hpb)
        · exact hmax b hb hpb
    · obtain ⟨a, ha, hpa⟩ := hex
      have hax : a = x := by
        rcases List.mem_cons.mp ha with hax | ha
        · exact hax
        · exact False.elim (ht ⟨a, ha, hpa⟩)
      subst a
      refine ⟨x, by simp, hpa, ?_⟩
      intro b hb hpb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.le_refl _
      · exact False.elim (ht ⟨b, hb, hpb⟩)

/-- Extract the same move from every target outside the identity branch, choosing
    the largest high singleton exactly as in the inverse algorithm. -/
theorem exists_move_from_Y {c : ℕ} {w : List ℕ}
    (hY : LocalY c w) (hnotX : ¬ LocalX c w) :
    ∃ P a T R, w = P ++ T ++ a :: R ∧ Move c P a T R := by
  classical
  have hex : ∃ a ∈ w, c ≤ a ∧ singletonAt a w := by
    apply Classical.byContradiction
    intro hnone
    apply hnotX
    intro a hca ha
    exact hnone ⟨a, singletonAt_mem ha, hca, ha⟩
  obtain ⟨a, _, ⟨hca, ha⟩, hmaxmem⟩ :=
    exists_greatest_in_list (fun a => c ≤ a ∧ singletonAt a w) w hex
  have hmax : ∀ x, c ≤ x → singletonAt x w → x ≤ a := by
    intro x hcx hx
    exact hmaxmem x (singletonAt_mem hx) ⟨hcx, hx⟩
  rcases ha with ⟨A, R, hw, hAa, hRa⟩
  let P := front (c ≤ ·) A
  let T := back (c ≤ ·) A
  have hPT : P ++ T = A := front_back _ _
  have hPhigh : ∀ x ∈ P, c ≤ x := front_all _ _
  have hTne : T ≠ [] := by
    intro hnil
    have hAhigh : ∀ x ∈ A, c ≤ x := by
      intro x hx
      have hAP : A = P := by simpa [hnil] using hPT.symm
      exact hPhigh x (hAP ▸ hx)
    apply hY a
    refine ⟨A, front (c ≤ ·) R, ?_, hAa, nextHigher_front _ hRa⟩
    rw [hw, front_append_of_all (c ≤ ·) A (a :: R) hAhigh]
    simp [front, hca]
  have hTlow : ∃ t ts, T = t :: ts ∧ t < c := by
    cases heq : T with
    | nil => exact False.elim (hTne heq)
    | cons t ts =>
      exact ⟨t, ts, rfl, Nat.lt_of_not_ge (back_head (c ≤ ·) A t ts heq)⟩
  have hPsmall : ∀ x ∈ P, x < a := by
    intro x hx
    exact hAa x (front_mem _ hx)
  have hTsmall : ∀ x ∈ T, x < a := by
    intro x hx
    exact hAa x (back_mem _ hx)
  have hw' : w = P ++ (T ++ a :: R) := by rw [hw, ← hPT, List.append_assoc]
  have hVP : ∀ x tail, T ++ a :: R = x :: tail → ¬ c ≤ x := by
    rcases hTlow with ⟨t, ts, heq, htc⟩
    rw [heq]
    intro x tail hx
    exact (List.cons.inj hx).1 ▸ Nat.not_le.mpr htc
  have hprefix : front (c ≤ ·) w = P := by
    rw [hw']
    exact front_of_split _ _ _ hPhigh hVP
  have hPnone : ∀ x, ¬ singletonAt x P := by
    intro x hx
    apply hY x
    simpa [hprefix] using hx
  have hRnone : LocalX c R := by
    intro x hcx hx
    have hax := singleton_gt_of_nextHigher hRa hx
    have hbefore : ∀ y ∈ A ++ [a], y < x := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Nat.lt_trans (hAa y hy) hax
      · simpa using (List.mem_singleton.mp hy) ▸ hax
    have hxw : singletonAt x w := by
      have hw'' : w = (A ++ [a]) ++ R := by simpa [List.append_assoc] using hw
      rw [hw'', singletonAt_append_of_all_lt (A ++ [a]) R hbefore]
      exact hx
    exact Nat.not_lt_of_ge (hmax x hcx hxw) hax
  exact ⟨P, a, T, R, by simpa [List.append_assoc] using hw',
    ⟨hPhigh, hPsmall, hPnone, hca, hTlow, hTsmall, hRa, hRnone⟩⟩


theorem Move.source_prefix {c a : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    front (c ≤ ·) (P ++ a :: (T ++ R)) = P ++ [a] := by
  have hp : ∀ x ∈ P ++ [a], c ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.highP x hx
    · exact (List.mem_singleton.mp hx) ▸ h.highA
  have hv : ∀ x tail, T ++ R = x :: tail → ¬ c ≤ x := by
    rcases h.lowT with ⟨t, ts, rfl, htc⟩
    intro x tail heq
    exact (List.cons.inj heq).1 ▸ Nat.not_le.mpr htc
  simpa only [List.append_assoc, List.singleton_append] using
    front_of_split (c ≤ ·) (P ++ [a]) (T ++ R) hp hv

theorem Move.target_prefix {c a : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    front (c ≤ ·) (P ++ T ++ a :: R) = P := by
  have hv : ∀ x tail, T ++ a :: R = x :: tail → ¬ c ≤ x := by
    rcases h.lowT with ⟨t, ts, rfl, htc⟩
    intro x tail heq
    exact (List.cons.inj heq).1 ▸ Nat.not_le.mpr htc
  simpa only [List.append_assoc] using
    front_of_split (c ≤ ·) P (T ++ a :: R) h.highP hv

theorem Move.source_notY {c a : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    ¬ LocalY c (P ++ a :: (T ++ R)) := by
  intro hy
  apply hy a
  rw [h.source_prefix]
  exact ⟨P, [], by simp, h.smallP, nextHigher_nil a⟩

theorem Move.target_notX {c a : ℕ} {P T R : List ℕ} (h : Move c P a T R) :
    ¬ LocalX c (P ++ T ++ a :: R) := by
  intro hx
  exact hx a h.highA h.target_pivot

/-- Source normal forms have a unique pivot and unique literal segments. -/
theorem Move.source_unique {c a b : ℕ} {P T R Q U S : List ℕ}
    (h : Move c P a T R) (k : Move c Q b U S)
    (heq : P ++ a :: (T ++ R) = Q ++ b :: (U ++ S)) :
    P = Q ∧ a = b ∧ T = U ∧ R = S := by
  have hp : P ++ [a] = Q ++ [b] := by
    rw [← h.source_prefix, heq, k.source_prefix]
  have ha : a = b := by
    have hh := congrArg List.reverse hp
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hh
    exact (List.cons.inj hh).1
  subst b
  have hPQ : P = Q := List.append_cancel_right hp
  subst Q
  have ht : T ++ R = U ++ S := (List.cons.inj (List.append_cancel_left heq)).2
  have hstopR : ∀ x tail, R = x :: tail → ¬ x < a := by
    intro x tail hx
    exact Nat.not_lt_of_ge (Nat.le_of_lt (h.nextR x tail hx))
  have hstopS : ∀ x tail, S = x :: tail → ¬ x < a := by
    intro x tail hx
    exact Nat.not_lt_of_ge (Nat.le_of_lt (k.nextR x tail hx))
  have hTU : T = U := by
    rw [← front_of_split (· < a) T R h.smallT hstopR, ht,
      front_of_split (· < a) U S k.smallT hstopS]
  subst U
  exact ⟨rfl, rfl, rfl, List.append_cancel_left ht⟩

/-- Target normal forms are unique: the pivot is the largest high singleton. -/
theorem Move.target_unique {c a b : ℕ} {P T R Q U S : List ℕ}
    (h : Move c P a T R) (k : Move c Q b U S)
    (heq : P ++ T ++ a :: R = Q ++ U ++ b :: S) :
    P = Q ∧ a = b ∧ T = U ∧ R = S := by
  have ha : a = b := Nat.le_antisymm
    (k.target_greatest h.highA (heq ▸ h.target_pivot))
    (h.target_greatest k.highA (heq.symm ▸ k.target_pivot))
  subst b
  have hPQ : P = Q := by rw [← h.target_prefix, heq, k.target_prefix]
  subst Q
  have ht : T ++ a :: R = U ++ a :: S := by
    apply List.append_cancel_left (as := P)
    simpa [List.append_assoc] using heq
  have hstop : ∀ x tail, a :: R = x :: tail → ¬ x < a := by
    intro x tail hx
    cases hx
    exact Nat.lt_irrefl a
  have hstop' : ∀ x tail, a :: S = x :: tail → ¬ x < a := by
    intro x tail hx
    cases hx
    exact Nat.lt_irrefl a
  have hTU : T = U := by
    rw [← front_of_split (· < a) T (a :: R) h.smallT hstop, ht,
      front_of_split (· < a) U (a :: S) k.smallT hstop']
  subst U
  exact ⟨rfl, rfl, rfl, (List.cons.inj (List.append_cancel_left ht)).2⟩

/-- The full local graph, including precisely the common identity branch. -/
def LocalGraph (c : ℕ) (w v : List ℕ) : Prop :=
  (w = v ∧ LocalX c w ∧ LocalY c w) ∨
  ∃ P a T R, Move c P a T R ∧ w = P ++ a :: (T ++ R) ∧ v = P ++ T ++ a :: R

theorem LocalGraph.source {c : ℕ} {w v : List ℕ} (h : LocalGraph c w v) : LocalX c w := by
  rcases h with h | ⟨P, a, T, R, hm, rfl, _⟩
  · exact h.2.1
  · exact hm.source_X

theorem LocalGraph.target {c : ℕ} {w v : List ℕ} (h : LocalGraph c w v) : LocalY c v := by
  rcases h with ⟨rfl, _, hy⟩ | ⟨P, a, T, R, hm, _, rfl⟩
  · exact hy
  · exact hm.target_Y

theorem LocalGraph.perm {c : ℕ} {w v : List ℕ} (h : LocalGraph c w v) : w.Perm v := by
  rcases h with ⟨rfl, _, _⟩ | ⟨P, a, T, R, _, rfl, rfl⟩
  · exact List.Perm.refl _
  · exact rotation_perm P T R a

theorem LocalGraph.low_subword {c : ℕ} {w v : List ℕ} (h : LocalGraph c w v) :
    w.filter (fun x => decide (x < c)) = v.filter (fun x => decide (x < c)) := by
  rcases h with ⟨rfl, _, _⟩ | ⟨P, a, T, R, hm, rfl, rfl⟩
  · rfl
  · exact rotation_filter P T R hm.highA

theorem LocalGraph.left_unique {c : ℕ} {w u v : List ℕ}
    (h : LocalGraph c w v) (k : LocalGraph c u v) : w = u := by
  rcases h with ⟨rfl, hx, hy⟩ | ⟨P, a, T, R, hm, rfl, rfl⟩
  · rcases k with ⟨rfl, _, _⟩ | ⟨Q, b, U, S, km, rfl, rfl⟩
    · rfl
    · exact False.elim (km.target_notX hx)
  · rcases k with ⟨rfl, hx, _⟩ | ⟨Q, b, U, S, km, rfl, heq⟩
    · exact False.elim (hm.target_notX hx)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hm.target_unique km heq
      rfl

theorem LocalGraph.right_unique {c : ℕ} {w v u : List ℕ}
    (h : LocalGraph c w v) (k : LocalGraph c w u) : v = u := by
  rcases h with ⟨rfl, hx, hy⟩ | ⟨P, a, T, R, hm, rfl, rfl⟩
  · rcases k with ⟨rfl, _, _⟩ | ⟨Q, b, U, S, km, rfl, rfl⟩
    · rfl
    · exact False.elim (km.source_notY hy)
  · rcases k with ⟨rfl, _, hy⟩ | ⟨Q, b, U, S, km, heq, rfl⟩
    · exact False.elim (hm.source_notY hy)
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hm.source_unique km heq
      rfl

theorem LocalGraph.exists_forward {c : ℕ} {w : List ℕ}
    (hn : w.Nodup) (hx : LocalX c w) : ∃ v, LocalGraph c w v := by
  classical
  by_cases hy : LocalY c w
  · exact ⟨w, Or.inl ⟨rfl, hx, hy⟩⟩
  · obtain ⟨P, a, T, R, rfl, hm⟩ := exists_move_from_X hn hx hy
    exact ⟨P ++ T ++ a :: R, Or.inr ⟨P, a, T, R, hm, rfl, rfl⟩⟩

theorem LocalGraph.exists_backward {c : ℕ} {v : List ℕ}
    (hy : LocalY c v) : ∃ w, LocalGraph c w v := by
  classical
  by_cases hx : LocalX c v
  · exact ⟨v, Or.inl ⟨rfl, hx, hy⟩⟩
  · obtain ⟨P, a, T, R, rfl, hm⟩ := exists_move_from_Y hy hx
    exact ⟨P ++ a :: (T ++ R), Or.inr ⟨P, a, T, R, hm, rfl, rfl⟩⟩

/-- Distinct-label source and target words, with no fixed ambient length. -/
def XWord (c : ℕ) := {w : List ℕ // w.Nodup ∧ LocalX c w}
def YWord (c : ℕ) := {w : List ℕ // w.Nodup ∧ LocalY c w}

noncomputable def localForward {c : ℕ} (w : XWord c) : YWord c := by
  let v := Classical.choose (LocalGraph.exists_forward w.property.1 w.property.2)
  have hv : LocalGraph c w.val v := Classical.choose_spec
    (LocalGraph.exists_forward w.property.1 w.property.2)
  exact ⟨v, hv.perm.nodup_iff.mp w.property.1, hv.target⟩

noncomputable def localBackward {c : ℕ} (v : YWord c) : XWord c := by
  let w := Classical.choose (LocalGraph.exists_backward v.property.2)
  have hw : LocalGraph c w v.val := Classical.choose_spec
    (LocalGraph.exists_backward v.property.2)
  exact ⟨w, hw.perm.nodup_iff.mpr v.property.1, hw.source⟩

theorem localForward_graph {c : ℕ} (w : XWord c) :
    LocalGraph c w.val (localForward w).val :=
  Classical.choose_spec (LocalGraph.exists_forward w.property.1 w.property.2)

theorem localBackward_graph {c : ℕ} (v : YWord c) :
    LocalGraph c (localBackward v).val v.val :=
  Classical.choose_spec (LocalGraph.exists_backward v.property.2)

/-- The all-length local single-letter transfer bijection. Its unique graph is
    the common identity branch or the literal rotation `P a T R ↔ P T a R`. -/
noncomputable def localEquiv (c : ℕ) : XWord c ≃ YWord c where
  toFun := localForward
  invFun := localBackward
  left_inv w := by
    apply Subtype.ext
    exact (localBackward_graph (localForward w)).left_unique (localForward_graph w)
  right_inv v := by
    apply Subtype.ext
    exact (localForward_graph (localBackward v)).right_unique (localBackward_graph v)

theorem localEquiv_perm (c : ℕ) (w : XWord c) :
    w.val.Perm ((localEquiv c) w).val := (localForward_graph w).perm

theorem localEquiv_low_subword (c : ℕ) (w : XWord c) :
    w.val.filter (fun x => decide (x < c)) =
      ((localEquiv c) w).val.filter (fun x => decide (x < c)) :=
  (localForward_graph w).low_subword

/-- A literal characterization ties the equivalence to the single-letter algorithm. -/
theorem localForward_eq_iff_graph {c : ℕ} (w : XWord c) (v : List ℕ) :
    (localForward w).val = v ↔ LocalGraph c w.val v := by
  constructor
  · intro heq
    exact heq ▸ localForward_graph w
  · intro h
    exact (localForward_graph w).right_unique h

theorem localForward_of_move {c a : ℕ} {P T R : List ℕ}
    (h : Move c P a T R) (hn : (P ++ a :: (T ++ R)).Nodup) :
    (localForward (⟨P ++ a :: (T ++ R), hn, h.source_X⟩ : XWord c)).val =
      P ++ T ++ a :: R := by
  apply (localForward_eq_iff_graph _ _).mpr
  exact Or.inr ⟨P, a, T, R, h, rfl, rfl⟩

theorem localForward_of_identity {c : ℕ} (w : XWord c) (hy : LocalY c w.val) :
    (localForward w).val = w.val := by
  apply (localForward_eq_iff_graph _ _).mpr
  exact Or.inl ⟨rfl, w.property.2, hy⟩

#print axioms localEquiv
#print axioms localEquiv_low_subword

end FixedPointTransfer
