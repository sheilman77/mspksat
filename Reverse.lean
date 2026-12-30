module

public import MSP
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-!
# Section 5. Recovering the exact count from an estimator

The reduction makes one call on the original formula, with precision set by
the number of occurring variables. All scales and the rounding operation are
computable on rationals. The work statement measures the price of the call
and keeps the input-size factor separate from the precision dependence.
-/
namespace MSP.Reverse

open Finset

-- BEGIN CHALLENGE DEFINITIONS
/-- Three distinct approximation contracts, in the order used in Section 5. -/
inductive Mode where
  | lower | twoSided | variance
  deriving DecidableEq, Repr

/-- The requested sampling or additive budget for a formula with r active bits. -/
def budget (m : Mode) (r : ℕ) : ℕ :=
  match m with
  | .lower => 2^(r+1)
  | .twoSided => 2^(r+2)
  | .variance => 2^(2*r+2)

/-- Accuracy at true probability p, for an estimator returning a. -/
def Accuracy (m : Mode) (B : ℕ) (p a : ℚ) : Prop :=
  match m with
  | .lower => a ≤ p ∧ p-a ≤ 1/(B:ℚ)
  | .twoSided => |p-a| ≤ 1/(B:ℚ)
  | .variance => (p-a)^2 ≤ p*(1-p)/(B:ℚ)

/-- The directional estimate rounds up. The symmetric estimates round to
the nearest integer, with ties rounded down. Ties cannot occur here. -/
def recover (m : Mode) (r : ℕ) (a : ℚ) : ℕ :=
  ⌈(2:ℚ)^r*a - (if m = .lower then 0 else 1/2)⌉₊

/-- Use only the active variable count when requesting the estimate. -/
def count (m : Mode) (estimateAt : ℕ → Form → ℚ) (F : Form) : ℕ :=
  let r := (scope F).card
  recover m r (estimateAt (budget m r) F)

/-- Integer formulation of subpower growth, with the same function at all exponents. -/
def Subpower (f : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, 1 ≤ B → (f B)^t ≤ C*B
-- END CHALLENGE DEFINITIONS

theorem budget_pos (m : Mode) (r : ℕ) : 1 ≤ budget m r := by
  cases m <;> exact Nat.pow_pos (by decide : (0:ℕ) < 2)

/-- No lower restriction on x is needed, even when the exact count is zero. -/
private theorem ceiling {x : ℚ} {c : ℕ} (hu : x ≤ c) (hl : (c:ℚ) < x + 1) :
    ⌈x⌉₊ = c := by
  apply Nat.le_antisymm (Nat.ceil_le.mpr hu)
  have hx : (c:ℚ) < (⌈x⌉₊ : ℚ) + 1 :=
    hl.trans_le (add_le_add_left (Nat.le_ceil x) 1)
  exact Nat.le_of_lt_succ (by exact_mod_cast hx)

private theorem nearest {c : ℕ} {x : ℚ} (h : |(c:ℚ)-x| ≤ 1/4) :
    ⌈x - 1/2⌉₊ = c := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  apply ceiling <;> linarith

/-- At the variance budget the scaled error is at most a quarter.
The argument uses the global variance bound, so it includes p = 0 and p = 1. -/
private theorem scaled_variance {x p a : ℚ} (hx : 0 < x)
    (h : (p-a)^2 ≤ p*(1-p)/(x^2*4)) : |(p-a)*x| ≤ 1/4 := by
  have h₁ := (le_div_iff₀ (by positivity : 0 < x^2*4)).mp h
  have h₂ : ((p-a)*x)^2 ≤ (1/4:ℚ)^2 := by
    rw [mul_pow]
    linarith only [h₁, sq_nonneg (2*p-1)]
  rw [← sq_abs] at h₂
  exact le_of_sq_le_sq h₂ (by norm_num)

/-- Rounding is exact for every numerator and every active dimension. -/
theorem recover_eq (m : Mode) (r c : ℕ) (a : ℚ)
    (ha : Accuracy m (budget m r) ((c:ℚ)/2^r) a) :
    recover m r a = c := by
  have hx : (0:ℚ) < 2^r := by positivity
  have he : ((c:ℚ)/2^r - a)*2^r = c - 2^r*a := by
    rw [sub_mul, div_mul_cancel₀ _ hx.ne', mul_comm a]
  cases m with
  | lower =>
    obtain ⟨hl,hu⟩ := ha
    have h₁ := (le_div_iff₀ hx).mp hl
    change (c:ℚ)/2^r-a ≤ 1 / (↑(2^(r+1) : ℕ) : ℚ) at hu
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hu
    have h₂ := (le_div_iff₀ (mul_pos hx (by norm_num : (0:ℚ) < 2))).mp hu
    simp only [recover, ite_true, sub_zero]
    apply ceiling
    · rw [mul_comm]; exact h₁
    · linarith only [he, h₂]
  | twoSided =>
    change |(c:ℚ)/2^r-a| ≤ 1 / (↑(2^(r+2) : ℕ) : ℚ) at ha
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, show (2:ℚ)^2 = 4 by norm_num] at ha
    have h₁ := (le_div_iff₀ (mul_pos hx (by norm_num : (0:ℚ) < 4))).mp ha
    simp only [recover, reduceCtorEq, ite_false]
    apply nearest
    rw [← he, abs_mul, abs_of_pos hx]
    linarith only [h₁]
  | variance =>
    change ((c:ℚ)/2^r-a)^2 ≤ (c/2^r)*(1-c/2^r) / (↑(2^(2*r+2) : ℕ) : ℚ) at ha
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm 2 r, pow_mul,
      show (2:ℚ)^2 = 4 by norm_num] at ha
    simp only [recover, reduceCtorEq, ite_false]
    apply nearest
    rw [← he]
    exact scaled_variance hx ha

/-- The ambient number of bits is irrelevant, even if indices are sparse. -/
theorem recover_mass (m : Mode) {n : ℕ} {F : Form} {a : ℚ} (hs : scope F ⊆ range n)
    (ha : Accuracy m (budget m (scope F).card) (mass n F) a) :
    recover m (scope F).card a = (models (scope F) F).card := by
  rw [mass_active hs] at ha
  exact recover_eq m _ _ a ha

/-- Every prescribed budget is at most the square of 2 · 2^r. -/
theorem budget_le (m : Mode) (r : ℕ) : budget m r ≤ (2*2^r)^2 := by
  rw [← Nat.pow_succ', ← Nat.pow_mul]
  cases m <;> simp only [budget] <;> apply Nat.pow_le_pow_right (by decide) <;> omega

/-- Subpower growth at any of the three precisions is subexponential in r. -/
theorem subexp_budget {f : ℕ → ℕ} (hf : Subpower f) (m : Mode) :
    SubexpCharge (fun r => f (budget m r)) := by
  intro t ht
  obtain ⟨C,hC,h⟩ := hf (t*2) (by omega)
  refine ⟨2*C,by omega,fun r => ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  calc
    (f (budget m r)^t)^2 = f (budget m r)^(t*2) := (Nat.pow_mul ..).symm
    _ ≤ C * budget m r := h _ (budget_pos m r)
    _ ≤ C^2 * (2*2^r)^2 :=
      Nat.mul_le_mul (by rw [sq]; exact Nat.le_mul_of_pos_left _ hC) (budget_le m r)
    _ = (2*C*2^r)^2 := by ring

/-- A single estimator satisfying any one of the three contracts yields
the exact active model count. The same subexponential envelope applies to
the call for all formulas, up to the input-size factor. -/
theorem reduction (m : Mode) (k : ℕ) (estimateAt : ℕ → Form → ℚ)
    (f : ℕ → ℕ) (hf : Subpower f)
    (ha : ∀ B : ℕ, 1 ≤ B → ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      Accuracy m B (exactCube F) (estimateAt B F)) :
    SubexpCharge (fun r => f (budget m r)) ∧
    ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) → count m estimateAt F = (models (scope F) F).card := by
  refine ⟨subexp_budget hf m, fun F hw => ?_⟩
  exact recover_eq m _ _ _ (ha _ (budget_pos m (scope F).card) F hw)

/-- Preserve the linear input-size factor on the single oracle call.
This is a price bound, separate from bit costs for encoding and rounding. -/
theorem reduction_work (m : Mode) (k : ℕ) (estimateAt : ℕ → Form → ℚ)
    (S : Form → ℕ) (work : ℕ → Form → ℕ) (f : ℕ → ℕ) (hf : Subpower f)
    (ha : ∀ B : ℕ, 1 ≤ B → ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      Accuracy m B (exactCube F) (estimateAt B F) ∧ work B F ≤ S F * f B) :
    ∃ g : ℕ → ℕ, SubexpCharge g ∧ ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      count m estimateAt F = (models (scope F) F).card ∧
      work (budget m (scope F).card) F ≤ S F * g (scope F).card := by
  obtain ⟨h₁,h₂⟩ := reduction m k estimateAt f hf (fun B hB F hw => (ha B hB F hw).1)
  exact ⟨_, h₁, fun F hw => ⟨h₂ F hw, (ha _ (budget_pos m (scope F).card) F hw).2⟩⟩

/-- The concrete Section 4 estimator already recovers the exact count at the
one-sided budget. No subpower work claim is needed for correctness. -/
theorem matching_count (k t : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ D A : ℕ, 2 ≤ D ∧ 1 ≤ A ∧ ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      count .lower (fun B G => (estimate (pickStrong k) D (cutoff k A B) G).value) F =
        (models (scope F) F).card := by
  obtain ⟨D,A,_,hd,ha,_,h⟩ := matching_sampling k t hk ht
  refine ⟨D,A,hd,ha,fun F hw => ?_⟩
  let n := (scope F).sup id + 1
  have hs : scope F ⊆ range n := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  have h₁ := h _ (budget_pos .lower (scope F).card) n F hw hs
  exact recover_mass .lower hs ⟨h₁.2.1, h₁.2.2.1⟩

end MSP.Reverse
