module

public import Joint
public import Reverse

@[expose] public section

/-!
# Section 6. Composition of work bounds

The number t of formulas stays fixed. The joint estimator spends
the original estimator's price at the enlarged integer budget 3^t(B+1)
for each of the 2^t intersections. There are 3^t signed terms.
-/

namespace MSP.Joint
open Finset

/-- A fixed number of calls at linearly enlarged precision, plus a fixed
per-input overhead, preserves the single subpower envelope. -/
theorem joint_subpower (t : ℕ) {w : ℕ → ℕ} (hw : Reverse.Subpower w) :
    Reverse.Subpower (fun B => 2^t * w (budget t B) + overhead t) := by
  intro r hr
  obtain ⟨C,hC,h⟩ := hw r hr
  refine ⟨(2^t + overhead t)^r * (C * (3^t*2)), by apply Nat.succ_le_of_lt; positivity, ?_⟩
  intro B hB
  let x := w (budget t B)
  have hm : (max 1 x)^r ≤ C * (3^t*2) * B := by
    rcases le_total 1 x with hx | hx
    · rw [max_eq_right hx]
      apply (h _ (budget_pos t B)).trans
      rw [budget, Nat.mul_assoc C _ B, Nat.mul_assoc (3^t) _ B]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    · rw [max_eq_left hx, one_pow]
      apply Nat.succ_le_of_lt; positivity
  have hx : 2^t * x + overhead t ≤ (2^t + overhead t) * max 1 x := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right ..))
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < (1:ℕ)) (le_max_left 1 x)))
  rw [Nat.mul_assoc ((2^t + overhead t)^r)]
  apply (Nat.pow_le_pow_left hx r).trans
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ hm

/-- Proposition 6.1, reducing both accuracy and structural work directly to
the one-sided approximation contract of Section 5. -/
theorem compose {k : ℕ} (t : ℕ) (est : ℕ → Form → ℚ) (cost : ℕ → Form → ℕ)
    (w : ℕ → ℕ) (hw : Reverse.Subpower w)
    (h : ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
      (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
        (est B F ≤ mass n F ∧ mass n F - est B F ≤ 1 / (B:ℚ)) ∧
        cost B F ≤ (F.card+1)*w B) :
    ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
    ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Fin t → Form),
      (∀ i, ∀ Q ∈ F i, Q.card ≤ k) → (∀ i, scope (F i) ⊆ range n) →
      ∀ H : Mask t → ℝ,
      (jointEstimate B (est (budget t B)) F H - mean n F H)^2 ≤ variance n F H / (B:ℝ) ∧
      (variance n F H = 0 → jointEstimate B (est (budget t B)) F H = mean n F H) ∧
      totalWork (cost (budget t B)) F ≤ size F * g B := by
  refine ⟨_,joint_subpower t hw,?_⟩
  intro B hB n F hw' hn H
  have single := h (budget t B) (budget_pos t B) n
  exact ⟨guarantee hB hw' hn (fun G hg hs => (single G hg hs).1) H,
    exact_of_zero_variance hB hw' hn (fun G hg hs => (single G hg hs).1) H,
    totalWork_bound hw' hn (fun G hg hs => (single G hg hs).2)⟩

end MSP.Joint
