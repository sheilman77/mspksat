module

public import Full
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Theorem 1.2. From integer budgets to real precision

The estimator uses the sample size ⌈1 / ε²⌉. Its parameters are independent
of the exponent η in the work bound. Only the implicit constant depends on η.
-/

namespace MSP.Fast
open Finset

private theorem budget_positive {ε : ℝ} (hε : 0 < ε) : 1 ≤ ⌈1 / ε^2⌉₊ :=
  Nat.ceil_pos.mpr (by positivity)

/-- The ceiling in the sample size can only improve the error guarantees. -/
private theorem precision_error_real {p a : ℚ} {ε : ℝ} (hε : 0 < ε)
    (ha : 0 ≤ a) (hl : a ≤ p) (hp : p ≤ 1)
    (he : p - a ≤ 1 / (⌈1 / ε^2⌉₊ : ℚ))
    (hv : (p - a)^2 ≤ p * (1 - p) / (⌈1 / ε^2⌉₊ : ℚ)) :
    let x : ℝ := a
    let y : ℝ := p
    0 ≤ x ∧ x ≤ y ∧ y - x ≤ ε^2 ∧ (x - y)^2 ≤ ε^2 * y * (1 - y) := by
  intro x y
  let B := ⌈1 / ε^2⌉₊
  have hB : 0 < B := budget_positive hε
  have hscale : 1 / (B : ℝ) ≤ ε^2 :=
    (one_div_le (by positivity) (by positivity)).mpr (Nat.le_ceil _)
  have h₀ : 0 ≤ x := by unfold x; exact_mod_cast ha
  have h₁ : x ≤ y := by unfold x y; exact_mod_cast hl
  have h₂ : y ≤ 1 := by unfold y; exact_mod_cast hp
  have h₃ : y - x ≤ 1 / (B : ℝ) := by
    simpa only [x,y,B,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr he
  refine ⟨h₀,h₁,h₃.trans hscale,?_⟩
  calc
    (x - y)^2 = (y - x)^2 := by ring
    _ ≤ y * (1 - y) / (B : ℝ) := by unfold y x B; exact_mod_cast hv
    _ = 1 / (B : ℝ) * (y * (1 - y)) := by ring
    _ ≤ ε^2 * (y * (1 - y)) :=
      mul_le_mul_of_nonneg_right hscale (mul_nonneg (h₀.trans h₁) (sub_nonneg.mpr h₂))
    _ = _ := (mul_assoc ..).symm

/-- For 0 < ε ≤ 1, the rounded budget is at most twice the unrounded one.
Choose t with ηt ≥ 1 and compare the two work bounds after raising to t. -/
private theorem precision_work_real {g : ℕ → ℕ} (hg : Reverse.Subpower g)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (g ⌈1 / ε^2⌉₊ : ℝ) ≤ C * ε^(-2 * η) := by
  obtain ⟨t,ht⟩ := exists_nat_ge (1 / η)
  have htpos : 0 < (t : ℝ) := lt_of_lt_of_le (by positivity) ht
  have ht' : 0 < t := by exact_mod_cast htpos
  have hηt : 1 ≤ (t : ℝ) * η := (div_le_iff₀ hη).mp ht
  obtain ⟨c,hc,bound⟩ := hg t ht'
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  refine ⟨2 * (c : ℝ),by linarith,?_⟩
  intro ε hε hε₁
  let B := ⌈1 / ε^2⌉₊
  have hB : (B : ℝ) ≤ 2 * (1 / ε^2) := by
    have hu : 1 ≤ 1 / ε^2 := (one_le_div (by positivity)).mpr (by nlinarith)
    have h := Nat.ceil_lt_add_one (show 0 ≤ 1 / ε^2 by positivity)
    unfold B
    linarith
  have hpow : 1 / ε^2 ≤ (ε^(-2 * η))^t := by
    rw [← Real.rpow_mul_natCast hε.le,one_div,← Real.rpow_ofNat,← Real.rpow_neg hε.le]
    apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
    linarith
  apply le_of_pow_le_pow_left₀ ht'.ne' (by positivity)
  rw [mul_pow]
  calc
    (g B : ℝ)^t ≤ (c : ℝ) * B := by exact_mod_cast bound B (budget_positive hε)
    _ ≤ (c : ℝ) * (2 * (1 / ε^2)) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 2 * (c : ℝ) * (1 / ε^2) := by ring
    _ ≤ _ := mul_le_mul (le_self_pow₀ (by linarith) ht'.ne') hpow
      (by positivity) (by positivity)

/-- Theorem 1.2. Accuracy for every positive precision and the asymptotic
work bound for 0 < ε ≤ 1 under the exact-counting price hypothesis. -/
theorem precision_main (k : ℕ) (hk : 1 ≤ k) :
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
  obtain ⟨d,A,acc,work_bound⟩ := uniform k hk
  refine ⟨d,A,?_,?_⟩
  · intro ε hε n F hw hn
    obtain ⟨_,_,_,nonneg,lo,add,_,variance⟩ := acc _ (budget_positive hε) n F hw hn
    exact precision_error_real hε nonneg lo (mass_le_one n F) add variance
  intro c work hp η hη
  obtain ⟨g,hg,bound⟩ := work_bound c work hp
  obtain ⟨C,hC,h⟩ := precision_work_real hg hη
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ n F hw hn
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h ε hε hε₁) (by positivity))
  exact_mod_cast bound _ (budget_positive hε) n F hw hn

end MSP.Fast
