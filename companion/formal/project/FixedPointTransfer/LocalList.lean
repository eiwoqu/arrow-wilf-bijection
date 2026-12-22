import FixedPointTransfer.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

set_option autoImplicit false

namespace FixedPointTransfer

theorem singletonAt_append_of_all_lt {x : ℕ} (A B : List ℕ)
    (h : ∀ y ∈ A, y < x) :
    singletonAt x (A ++ B) ↔ singletonAt x B := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have ha : a < x := h a (by simp)
    have hA : ∀ y ∈ A, y < x := fun y hy => h y (by simp [hy])
    simp only [List.cons_append, singletonAt_cons]
    simpa [Nat.ne_of_lt ha, ha] using ih hA

theorem nextHigher_append_barrier {x a : ℕ} (P R : List ℕ) (h : x < a) :
    nextHigher x (P ++ a :: R) ↔ nextHigher x P := by
  cases P with
  | nil => simp [h]
  | cons b P => simp

theorem singletonAt_barrier {x a : ℕ} (P R : List ℕ) (h : x < a) :
    singletonAt x (P ++ a :: R) ↔ singletonAt x P := by
  induction P with
  | nil =>
    simp [singletonAt_cons, Ne.symm (Nat.ne_of_lt h), Nat.not_lt_of_ge (Nat.le_of_lt h)]
  | cons b P ih =>
    simp only [List.cons_append, singletonAt_cons]
    rw [ih, nextHigher_append_barrier P R h]

theorem rotation_perm (P T R : List ℕ) (a : ℕ) :
    (P ++ a :: (T ++ R)).Perm (P ++ T ++ a :: R) := by
  simpa only [List.append_assoc] using
    (List.perm_middle (a := a) (l₁ := T) (l₂ := R)).symm.append_left P

theorem rotation_filter (P T R : List ℕ) {a c : ℕ} (ha : c ≤ a) :
    (P ++ a :: (T ++ R)).filter (fun x => decide (x < c)) =
      (P ++ T ++ a :: R).filter (fun x => decide (x < c)) := by
  simp [List.filter_append, Nat.not_lt_of_ge ha, List.append_assoc]

theorem split_at_unique {a : ℕ} {P R Q S : List ℕ}
    (hn : (P ++ a :: R).Nodup) (heq : P ++ a :: R = Q ++ a :: S) :
    P = Q ∧ R = S := by
  induction P generalizing Q with
  | nil =>
    cases Q with
    | nil =>
      simpa only [List.nil_append, List.cons.injEq, true_and] using heq
    | cons b Q =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have ha : a ∉ R := (List.nodup_cons.mp hn).1
      exact False.elim (ha (by rw [heq.2]; simp))
  | cons b P ih =>
    cases Q with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      have hb : b ∉ P ++ a :: R := (List.nodup_cons.mp hn).1
      exact False.elim (hb (by rw [heq.1]; simp))
    | cons d Q =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hPQ, hRS⟩ := ih (List.nodup_cons.mp hn).2 heq.2
      exact ⟨by simp [heq.1, hPQ], hRS⟩

end FixedPointTransfer

