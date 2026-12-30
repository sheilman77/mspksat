module

public import Full
public import Precision
public import TableCost
public import Race
public import Actual

public section

open MSP Finset

section
open MSP.Fast

/-- Theorem 1.2. Accuracy for every positive precision and the asymptotic
work bound for 0 < ε ≤ 1 under the exact-counting price hypothesis. -/
theorem MSPSubmission.precision_main (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
        scope F ⊆ range n →
        let B := ⌈1 / ε^2⌉₊
        let a : ℝ := (run (pickStrong k) k d A B F).value
        let p : ℝ := mass n F
        0 ≤ a ∧ a ≤ p ∧ p - a ≤ ε^2 ∧ (a - p)^2 ≤ ε^2 * p * (1 - p)) ∧
      ∀ (c : ℕ) (work : Form → ℕ), ClausePrice k c work →
        ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
            scope F ⊆ range n →
            (cost work (pickStrong k) k d A ⌈1 / ε^2⌉₊ F : ℝ) ≤
              ((F.card : ℝ) + 1) * C * ε^(-2 * η) := by
  exact MSP.Fast.precision_main k hk
end

/-- Lemma 2.1. The extractor returns h distinct width-j clauses. Only
the width-j clauses containing x enter its initial choice of sign. -/
theorem MSPSubmission.sunflower {F : Form} {j h x : ℕ} (hj : 2 ≤ j) (_hh : 2 ≤ h)
    (clean : ∀ Q ∈ F, Q.card = j → Set.InjOn Prod.fst (Q : Set Lit))
    (high : strongCut j h < vdeg F j x) :
    let (A,C) := StrongSearch.extract F j h x
    x ∈ vars C ∧ C.Nonempty ∧ C.card < j ∧ A ⊆ F ∧ A.card = h ∧
    (∀ Q ∈ A, Q.card = j ∧ C ⊆ Q ∧ (Q \ C).Nonempty ∧
      Disjoint (vars (Q \ C)) (vars C)) ∧
    ∀ Q ∈ A, ∀ R ∈ A, Q ≠ R → Disjoint (vars (Q \ C)) (vars (R \ C)) := by
  obtain ⟨hx,ne,small,sub,card,shape,pack⟩ := StrongSearch.extract_spec hj high
  refine ⟨hx,ne,small,sub,card,?_,pack⟩
  intro Q hQ
  obtain ⟨width,contains⟩ := shape Q hQ
  refine ⟨width,contains,?_,petal_avoids_core (clean Q (sub hQ) width) contains⟩
  change (Q \ (StrongSearch.extract F j h x).2).Nonempty
  rw [← card_pos,card_sdiff_of_subset contains,width]
  exact Nat.sub_pos_of_lt small

/-- Uniform accuracy, dyadic output, query-size and tree bounds for this estimator. -/
theorem MSPSubmission.main_result (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ D A C : ℕ, 2 ≤ D ∧ 1 ≤ A ∧ 1 ≤ C ∧
    ∀ B : ℕ, 1 ≤ B →
    ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
      let y := estimate (pickStrong k) D (cutoff k A B) F
      let p := mass n F
      0 ≤ y.value ∧ y.value ≤ p ∧ p - y.value ≤ 1 / (B : ℚ) ∧
      (p - y.value)^2 ≤ p * (1 - p) / (B : ℚ) ∧
      (∃ m : ℕ, m ≤ 2^y.peak ∧ y.value = (m : ℚ) / 2^y.peak) ∧
      y.peak ≤ C * (B.log2 + 1) ∧ y.leaves^(2*t) ≤ C*B ∧
      y.calls + 1 = 2*y.leaves := by
  exact MSP.matching_sampling k t hk ht

/-- Structural work under the explicit subexponential bound on exact-query prices. -/
theorem MSPSubmission.conditional_work (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    WorkMSP k t (pickStrong k) := by
  exact MSP.strong_work k t hk ht

section
open MSP.Fast

/-- Section 5. One choice of parameters works at every precision. -/
theorem MSPSubmission.uniform (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ,
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
        scope F ⊆ range n → Success (pickStrong k) k d A B n F) ∧
      ∀ (c : ℕ) (work : Form → ℕ), ClausePrice k c work →
        ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
        ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
          scope F ⊆ range n →
          cost work (pickStrong k) k d A B F ≤ (F.card+1)*g B := by
  exact MSP.Fast.uniform k hk
end

section
open MSP.Fast

/-- Section 5. Sharp width-three bound with the fractional powers cleared. -/
theorem MSPSubmission.width_three :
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
  exact MSP.Fast.width_three
end

section
open MSP.Reverse

/-- Section 5. Recovery and subexponential cost for all three error contracts. -/
theorem MSPSubmission.exact_count (m : Mode) (k : ℕ) (estimateAt : ℕ → Form → ℚ)
    (S : Form → ℕ) (work : ℕ → Form → ℕ) (f : ℕ → ℕ) (hf : Subpower f)
    (ha : ∀ B : ℕ, 1 ≤ B → ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      Accuracy m B (exactCube F) (estimateAt B F) ∧ work B F ≤ S F * f B) :
    ∃ g : ℕ → ℕ, SubexpCharge g ∧ ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      count m estimateAt F = (models (scope F) F).card ∧
      work (budget m (scope F).card) F ≤ S F * g (scope F).card := by
  exact MSP.Reverse.reduction_work m k estimateAt S work f hf ha
end

section
open MSP.Race

/-- Section 5. Qualitative subexponential query charges suffice by parallel simulation. -/
theorem MSPSubmission.qualitative (k : ℕ) (hk : 1 ≤ k) :
    ∃ base : Entry, 2 ≤ base.1 ∧ 1 ≤ base.2 ∧ ∀ work : Form → ℕ,
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
        (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
        let a := answer base work k B F
        0 ≤ a ∧ a ≤ mass n F ∧ mass n F - a ≤ 1 / (B:ℚ) ∧
          (mass n F - a)^2 ≤ mass n F * (1-mass n F)/(B:ℚ)) ∧
      (∀ f : ℕ → ℕ, SubexpCharge f →
        (∀ G : Form, (∀ Q ∈ G, Q.card ≤ k) → work G ≤ f (querySize G)) →
        ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
          ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
            (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
            raceWork base work k B F ≤ (F.card+1)*g B) := by
  exact MSP.Race.uniform_width k hk
end

section
open MSP.Fast

/-- Section 6. Arbitrary real scores, with exactness on constant supports. -/
theorem MSPSubmission.joint_accuracy (k : ℕ) (hk : 1 ≤ k) :
    ∃ d A : ℕ, ∀ (t B : ℕ), 1 ≤ B → ∀ (n : ℕ) (F : Fin t → Form),
      (∀ i, ∀ Q ∈ F i, Q.card ≤ k) → (∀ i, scope (F i) ⊆ range n) →
      ∀ H : Joint.Mask t → ℝ,
      let oracle := fun G => (run (pickStrong k) k d A (Joint.budget t B) G).value
      let ans := Joint.jointEstimate B oracle F H
      (ans - Joint.mean n F H)^2 ≤ Joint.variance n F H / (B:ℝ) ∧
      (Joint.variance n F H = 0 → ans = Joint.mean n F H) ∧
      ∀ c : ℝ, (∀ u ⊆ range n, H (Joint.pattern n F u) = c) → ans = c := by
  exact MSP.Fast.joint_accuracy k hk
end

section
open MSP.Fast

/-- The arity t affects only the constant. The input includes the 2^t scores. -/
theorem MSPSubmission.joint_work (k : ℕ) (hk : 1 ≤ k) :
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
  exact MSP.Fast.joint_all k hk
end
