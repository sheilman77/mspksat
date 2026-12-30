module

public import Scale

@[expose] public section

/-!
# Section 5. A single subpower bound for each fixed width

The exponent and the precision scale are independent of the requested power
saving. Only the multiplicative constant in the proof depends on that saving.
-/
namespace MSP.Fast

-- BEGIN CHALLENGE DEFINITIONS
/-- Exponent for the branch count and the price of an exact leaf. -/
def energy (d x : ℕ) : ℕ := x * v x / D d x + 1

/-- Input scale taken from the bit length of B with a fixed width-dependent offset. -/
def scale (k A B : ℕ) : ℕ := B.log2 + k + 1 + A
-- END CHALLENGE DEFINITIONS

/-- The exponent divided by x tends to zero. Absorb both the floor
and its added unit, even when the prescribed multiplier is zero. -/
theorem energy_small (d L : ℕ) : ∃ x₀ : ℕ, ∀ x ≥ x₀, L * energy d x ≤ x := by
  obtain ⟨x₀,h⟩ := eventual d (2*L)
  refine ⟨x₀,fun x hx => ?_⟩
  obtain ⟨_,hd,hl,hu,_,_⟩ := h x hx
  have hv : 1 ≤ v x := by unfold v; omega
  have hx₂ := (Nat.le_mul_of_pos_right (2*L) hv).trans (hl.trans hu)
  have hq : 2*L * (x*v x / D d x) ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < D d x)
    calc
      _ = 2*L * ((x*v x / D d x) * D d x) := mul_assoc ..
      _ ≤ 2*L * (x*v x) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = x * (2*L*v x) := by ring
      _ ≤ x * D d x := Nat.mul_le_mul_left _ hl
  rw [mul_assoc] at hq
  rw [energy, mul_add, mul_one]
  omega

private theorem energy_le (d x y : ℕ) (hxy : x ≤ y) : energy d x ≤ y*(y+1)+1 := by
  have hv : v x ≤ y+1 :=
    Nat.add_le_add_right ((Nat.log2_le_self (u x)).trans ((Nat.log2_le_self x).trans hxy)) 1
  exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.mul_le_mul hxy hv)) 1

/-- A precision cost of 2^(c·energy) is subpower in B. The finite prefix
is covered explicitly without a monotonicity assumption on energy. -/
theorem energy_subpower (k A d c : ℕ) :
    Reverse.Subpower (fun B => 2^(c * energy d (scale k A B))) := by
  intro t _
  obtain ⟨x₀,h⟩ := energy_small d (c*t)
  let M := c*t * (x₀*(x₀+1)+1)
  refine ⟨2^(k+1+A+M), Nat.one_le_two_pow, fun B hB => ?_⟩
  change (2^(c * energy d (scale k A B)))^t ≤ 2^(k+1+A+M)*B
  rw [← Nat.pow_mul, mul_right_comm c]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega : B ≠ 0)))
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rcases le_total x₀ (scale k A B) with h₁|h₂
  · have hz := h _ h₁
    unfold scale at hz ⊢
    omega
  · have hz : c*t * energy d (scale k A B) ≤ M :=
      Nat.mul_le_mul_left _ (energy_le d _ _ h₂)
    omega

end MSP.Fast
