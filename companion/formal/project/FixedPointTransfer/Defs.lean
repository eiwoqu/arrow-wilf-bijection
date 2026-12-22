import Mathlib.Data.List.Basic

set_option autoImplicit false

namespace FixedPointTransfer

/-- The next letter, when present, is greater than `a`. -/
def nextHigher (a : ℕ) (R : List ℕ) : Prop :=
  ∀ b tail, R = b :: tail → a < b

/-- `a` is a singleton record block: all preceding letters are smaller,
    and the next letter, when present, is larger. -/
def singletonAt (a : ℕ) (w : List ℕ) : Prop :=
  ∃ P R, w = P ++ a :: R ∧ (∀ x ∈ P, x < a) ∧ nextHigher a R

@[simp] theorem nextHigher_nil (a : ℕ) : nextHigher a [] := by
  intro b tail h
  cases h

@[simp] theorem nextHigher_cons (a b : ℕ) (R : List ℕ) :
    nextHigher a (b :: R) ↔ a < b := by
  constructor
  · intro h
    exact h b R rfl
  · intro h c tail heq
    cases heq
    exact h

@[simp] theorem singletonAt_nil (a : ℕ) : ¬ singletonAt a [] := by
  rintro ⟨P, R, h, _, _⟩
  have := congrArg List.length h
  simp at this

/-- Membership follows from the literal decomposition, without a permutation assumption. -/
theorem singletonAt_mem {a : ℕ} {w : List ℕ} (h : singletonAt a w) : a ∈ w := by
  rcases h with ⟨P, R, rfl, _, _⟩
  simp

/-- Recursive characterization used by the executable local construction. -/
theorem singletonAt_cons (a x : ℕ) (w : List ℕ) :
    singletonAt a (x :: w) ↔
      (x = a ∧ nextHigher a w) ∨ (x < a ∧ singletonAt a w) := by
  constructor
  · rintro ⟨P, R, heq, hP, hR⟩
    cases P with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨hxa, hwr⟩
        exact Or.inl ⟨hxa, hwr.symm ▸ hR⟩
    | cons y P =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hxy, hwr⟩
        subst y
        exact Or.inr ⟨hP x (by simp), P, R, hwr,
          fun z hz => hP z (by simp [hz]), hR⟩
  · rintro (⟨rfl, hR⟩ | ⟨hxa, P, R, rfl, hP, hR⟩)
    · exact ⟨[], w, rfl, by simp, hR⟩
    · refine ⟨x :: P, R, rfl, ?_, hR⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxa
      · exact hP z hz

end FixedPointTransfer
