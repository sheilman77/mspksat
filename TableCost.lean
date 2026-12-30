module

public import Full

public section

/-!
# Proposition 6.1 with a common precision bound for all table sizes

The single-formula work estimate supplies a function w of the budget.
For a table on t bits the new budget is 3^t (B+1). It is at most B²
once B ≥ 2·3^t. Taking a maximum up to B² gives one subpower function
for every t. The initial budgets affect only the multiplicative constant.
-/

namespace MSP.Joint
open Finset

/-- Only positive budgets matter. Include 1 so fixed work can be absorbed. -/
private def envelope (w : ℕ → ℕ) (B : ℕ) :=
  max 1 ((range (B^2)).sup fun i => w (i+1))

private theorem envelope_subpower {w : ℕ → ℕ} (hw : Reverse.Subpower w) :
    Reverse.Subpower (envelope w) := by
  intro r hr
  obtain ⟨C,hC,h⟩ := hw (r*2) (by omega)
  refine ⟨C,hC,fun B hB => ?_⟩
  have hpos : 0 < B^2 := by positivity
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (range (B^2))
    ⟨0,mem_range.mpr hpos⟩ (fun j => w (j+1))
  rw [envelope,he]
  rcases le_total 1 (w (i+1)) with h₁ | h₁
  · rw [max_eq_right h₁]
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul, mul_pow]
    exact (h (i+1) (Nat.succ_pos _)).trans
      (Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_of_pos_right _ hC) (mem_range.mp hi))
  · rw [max_eq_left h₁,one_pow]
    exact Nat.mul_pos hC hB

private theorem envelope_covers (w : ℕ → ℕ) (t B x : ℕ)
    (hB : 1 ≤ B) (hb : B ≤ x) (ht : 2 * 3^t ≤ x) :
    w (budget t B) ≤ envelope w x := by
  have hm : budget t B ≤ x^2 := by
    calc
      _ ≤ 3^t * (2*B) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*3^t*B := by ring
      _ ≤ x^2 := by rw [sq]; exact Nat.mul_le_mul ht hb
  let n := budget t B - 1
  have hp := budget_pos t B
  have hn : n+1 = budget t B := Nat.sub_add_cancel hp
  have hi : n ∈ range (x^2) := mem_range.mpr (by omega)
  have hc := le_sup (f := fun i => w (i+1)) hi
  rw [hn] at hc
  exact hc.trans (le_max_right ..)

/-- Choose the precision factor before the arity of H. -/
theorem common_precision {w : ℕ → ℕ} (hw : Reverse.Subpower w) :
    ∃ g : ℕ → ℕ, Reverse.Subpower g ∧ ∀ t : ℕ, ∃ C : ℕ, 1 ≤ C ∧
      ∀ B : ℕ, 1 ≤ B → 2^t * w (budget t B) + overhead t ≤ C * g B := by
  refine ⟨envelope w, envelope_subpower hw, fun t => ?_⟩
  let N := 2*3^t
  have hN : 1 ≤ envelope w N := le_max_left ..
  refine ⟨2^t * envelope w N + overhead t,
    (Nat.mul_pos Nat.one_le_two_pow hN).trans_le (Nat.le_add_right ..), ?_⟩
  intro B hB
  have h1 : 1 ≤ envelope w B := le_max_left ..
  have hw' : w (budget t B) ≤ envelope w N * envelope w B := by
    rcases le_total B N with h | h
    · exact (envelope_covers w t B N hB h le_rfl).trans (Nat.le_mul_of_pos_right _ h1)
    · exact (envelope_covers w t B B hB le_rfl h).trans (Nat.le_mul_of_pos_left _ hN)
  rw [add_mul, mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hw') (Nat.le_mul_of_pos_right _ h1)

end MSP.Joint

namespace MSP.Fast
open Finset

/-- The arity t affects only the constant. The input includes the 2^t scores. -/
theorem joint_all (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ, ∀ (c : ℕ) (work : Form → ℕ), ClausePrice k c work →
      ∃ g : ℕ → ℕ, Reverse.Subpower g ∧ ∀ t : ℕ, ∃ C : ℕ, 1 ≤ C ∧
      ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Fin t → Form),
        (∀ i, ∀ Q ∈ F i, Q.card ≤ k) → (∀ i, scope (F i) ⊆ range n) →
        ∀ H : Joint.Mask t → ℝ,
        let oracle := fun G => (run (pickStrong k) k d A (Joint.budget t B) G).value
        let ans := Joint.jointEstimate B oracle F H
        (ans - Joint.mean n F H)^2 ≤ Joint.variance n F H / (B:ℝ) ∧
        (Joint.variance n F H = 0 → ans = Joint.mean n F H) ∧
        Joint.totalWork (cost work (pickStrong k) k d A (Joint.budget t B)) F ≤
          Joint.inputSize F * (C * g B) := by
  obtain ⟨d,A,acc,bound⟩ := uniform k hk
  refine ⟨d,A,?_⟩
  intro c work hp
  obtain ⟨w,hw,bill⟩ := bound c work hp
  obtain ⟨g,hg,cover⟩ := Joint.common_precision hw
  refine ⟨g,hg,fun t => ?_⟩
  obtain ⟨C,hC,h⟩ := cover t
  refine ⟨C,hC,?_⟩
  intro B hB n F hF hs H oracle ans
  have hb := Joint.budget_pos t B
  have ok (G : Form) (wG : ∀ Q ∈ G, Q.card ≤ k) (sG : scope G ⊆ range n) :
      oracle G ≤ mass n G ∧ mass n G - oracle G ≤ 1 / (Joint.budget t B : ℚ) := by
    obtain ⟨_,_,_,_,lo,add,_⟩ := acc _ hb n G wG sG
    exact ⟨lo,add⟩
  exact ⟨Joint.guarantee hB hF hs ok H, Joint.exact_of_zero_variance hB hF hs ok H,
    (Joint.totalWork_bound hF hs (bill _ hb n)).trans
      (Nat.mul_le_mul (Nat.le_add_right _ _) (h B hB))⟩

end MSP.Fast
