module

public import Uniform
public import PriceInput
public import JointWork

@[expose] public section

/-!
# Uniform estimation and real-valued outputs

The algorithmic parameters are chosen before the price, precision, formula
and ambient number of bits. The work model is structural. Theorems without
a price premise are valid with the reference exhaustive counter.
-/
namespace MSP.Fast
open Finset

/-- Substitute any correct exact counter at the selected cutoff. The
doubling tests themselves only count discarded branches. -/
theorem run_with_counter {count : Form → ℚ} (hc : ∀ F, count F = exactCube F)
    (pick : ℕ → Form → Pick) (k d A B : ℕ) (F : Form) :
    solve count (pick (D d (scale k A B))) packClauses (2^index pick k d A B F) F =
      run pick k d A B F :=
  replace_exact hc pick _ _ F

/-- Section 5, all fixed widths. For each width there is one algorithm.
The error result is independent of the exact-counting price hypothesis. -/
theorem uniform (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ,
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
        scope F ⊆ range n → Success (pickStrong k) k d A B n F) ∧
      ∀ (c : ℕ) (work : Form → ℕ), ClausePrice k c work →
        ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
        ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
          scope F ⊆ range n →
          cost work (pickStrong k) k d A B F ≤ (F.card+1)*g B := by
  obtain ⟨d,hd⟩ := strong_polynomial k
  obtain ⟨A,_,acc,bound⟩ := family k 2 1 d (pickStrong k)
    (fun z hz => strongPolicy k z hk hz)
    (fun z hz => pickStrong_spec k z hk hz) (fun z hz => by
      rw [one_mul]; exact hd z hz)
  refine ⟨d,A,acc,?_⟩
  intro c work hp
  obtain ⟨L,hL⟩ := bound _ work hp.toPrice
  exact ⟨_,energy_subpower k A d L,hL⟩

/-- Section 5 at width three. Put x = floor(log₂ B) + 4 + A. The exponent
j in the cost bound satisfies j⁸ floor(log₂ x) ≤ C x⁸ v⁶, with v the bit
length of floor(log₂ x). This clears both fractional powers in the paper. -/
theorem width_three :
    ∃ A : ℕ,
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ 3) →
        scope F ⊆ range n → Success Triple.pick 3 3 A B n F) ∧
      ∀ (c : ℕ) (work : Form → ℕ), ClausePrice 3 c work →
        ∃ (C : ℕ) (j : ℕ → ℕ), Reverse.Subpower (fun B => 2^(j B)) ∧
        ∀ B : ℕ, 1 ≤ B →
          let x := scale 3 A B
          (j B)^8 * u x ≤ C * x^8 * (v x)^6 ∧
          ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ 3) → scope F ⊆ range n →
            cost work Triple.pick 3 3 A B F ≤ (F.card+1)*2^(j B) := by
  obtain ⟨A,sc,acc,bound⟩ := family 3 64 512 3 Triple.pick Triple.policy
    Triple.validSelector Triple.slots_bound
  refine ⟨A,acc,?_⟩
  intro c work hp
  obtain ⟨L,hL⟩ := bound _ work hp.toPrice
  refine ⟨L^8 * 2^16, fun B => L * energy 3 (scale 3 A B),
    energy_subpower 3 A 3 L,?_⟩
  intro B hB x
  refine ⟨?_, hL B hB⟩
  have h := width_three_rate x (energy 3 x) (by unfold x scale; omega) (sc B).2 rfl
  change (L * energy 3 x)^8 * u x ≤ _
  rw [mul_pow,mul_assoc]
  exact (Nat.mul_le_mul_left (L^8) h).trans_eq (by ring)

/-- Proposition 6.1, with the actual Section 5 estimator in every table
entry. The same width parameters work for all table sizes. -/
theorem joint (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ, ∀ (t c : ℕ) (work : Form → ℕ), ClausePrice k c work →
      ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
      ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Fin t → Form),
        (∀ i, ∀ Q ∈ F i, Q.card ≤ k) → (∀ i, scope (F i) ⊆ range n) →
        ∀ H : Joint.Mask t → ℝ,
        let oracle := fun G => (run (pickStrong k) k d A (Joint.budget t B) G).value
        let ans := Joint.jointEstimate B oracle F H
        (ans - Joint.mean n F H)^2 ≤ Joint.variance n F H / (B:ℝ) ∧
        (Joint.variance n F H = 0 → ans = Joint.mean n F H) ∧
        Joint.totalWork (cost work (pickStrong k) k d A (Joint.budget t B)) F ≤
          Joint.size F * g B := by
  obtain ⟨d,A,acc,bound⟩ := uniform k hk
  refine ⟨d,A,?_⟩
  intro t c work hp
  obtain ⟨w,hw,hb⟩ := bound c work hp
  apply Joint.compose (k := k) t (fun B G => (run (pickStrong k) k d A B G).value)
    (cost work (pickStrong k) k d A) w hw
  intro B hB n F hF hs
  obtain ⟨_,_,_,_,lo,add,_⟩ := acc B hB n F hF hs
  exact ⟨⟨lo,add⟩,hb B hB n F hF hs⟩


/-- The joint accuracy statement with the uniform algorithm and no work
hypothesis. A score constant on the realized patterns is recovered exactly. -/
theorem joint_accuracy (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ, ∀ (t B : ℕ), 1 ≤ B → ∀ (n : ℕ) (F : Fin t → Form),
      (∀ i, ∀ Q ∈ F i, Q.card ≤ k) → (∀ i, scope (F i) ⊆ range n) →
      ∀ H : Joint.Mask t → ℝ,
      let oracle := fun G => (run (pickStrong k) k d A (Joint.budget t B) G).value
      let ans := Joint.jointEstimate B oracle F H
      (ans - Joint.mean n F H)^2 ≤ Joint.variance n F H / (B:ℝ) ∧
      (Joint.variance n F H = 0 → ans = Joint.mean n F H) ∧
      ∀ c : ℝ, (∀ u ⊆ range n, H (Joint.pattern n F u) = c) → ans = c := by
  obtain ⟨d,A,h,_⟩ := uniform k hk
  refine ⟨d,A,?_⟩
  intro t B hb n F hw hn H oracle ans
  have acc (G : Form) (w : ∀ Q ∈ G, Q.card ≤ k) (s : scope G ⊆ range n) :
      oracle G ≤ mass n G ∧ mass n G - oracle G ≤ 1 / (Joint.budget t B : ℚ) := by
    obtain ⟨_,_,_,_,lo,add,_⟩ := h _ (Joint.budget_pos t B) n G w s
    exact ⟨lo,add⟩
  exact ⟨Joint.guarantee hb hw hn acc H,Joint.exact_of_zero_variance hb hw hn acc H,
    Joint.exact_on_support hb hw hn acc H⟩

end MSP.Fast
