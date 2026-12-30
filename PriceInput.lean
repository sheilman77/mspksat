module

public import Rates

@[expose] public section

/-!
# Section 5. Pointwise exact-counter prices suffice

The internal tree argument uses an upper bound m on the size of all
terminal instances. The exact counting theorem itself need only control
the actual number of clauses at each leaf. These lemmas pass between
the two formulations and absorb polynomial overhead for compact inputs.
-/

namespace MSP.Fast

-- BEGIN CHALLENGE DEFINITIONS
/-- Quantitative cost hypothesis at the actual clause count t. In base two
the exponent is at most c(t+1)/(1+⌊√⌊log₂ t⌋⌋), including t = 0. -/
def ClausePrice (k c : ℕ) (work : Form → ℕ) : Prop :=
  ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
    work F ^ (F.card.log2.sqrt + 1) ≤ 2^(c*(F.card+1))
-- END CHALLENGE DEFINITIONS

/-- The step changes in the rounded logarithm and square root cost at
most a constant in the exponent when passing to a larger size bound. -/
theorem size_ratio {n m : ℕ} (hn : n ≤ m) :
    (n+1)*(m.log2.sqrt+1) ≤ 4*(m+1)*(n.log2.sqrt+1) := by
  let t := (m+1)/(n+1)+1
  have h₁ : t * (n+1) ≤ 2*(m+1) := by
    unfold t
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (m+1) (n+1)
    omega
  have h₂ : m < t * (n+1) := by
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < n+1)).mp
      (Nat.lt_succ_self ((m+1)/(n+1)))
    exact lt_trans (Nat.lt_succ_self _) h
  have ht : 1 ≤ t := Nat.succ_pos _
  have hlog : m.log2 ≤ t + n.log2 := by
    by_cases hm : m = 0
    · simp [hm]
    have hu := h₂.trans_le (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_log2_self)
    rw [← pow_add, ← add_assoc] at hu
    have h₃ := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ) < 2)).mp
      ((Nat.log2_self_le hm).trans_lt hu)
    omega
  let z := n.log2.sqrt + 1
  have hz : 1 ≤ z := Nat.succ_pos _
  have hs : m.log2.sqrt + 1 ≤ t + z := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.mpr
    have h₃ : n.log2 < z^2 := Nat.lt_succ_sqrt' _
    nlinarith [Nat.mul_le_mul_left t hz]
  have hprod : t + z ≤ 2*t*z := by
    have htz := Nat.le_mul_of_pos_left z ht
    have hzt := Nat.le_mul_of_pos_right t hz
    nlinarith
  calc
    _ ≤ (n+1)*(2*t*z) := Nat.mul_le_mul_left _ (hs.trans hprod)
    _ = 2*(t*(n+1))*z := by ring
    _ ≤ 2*(2*(m+1))*z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
    _ = _ := by change _ = 4*(m+1)*z; ring

theorem pad_price {n m c w : ℕ} (hn : n ≤ m)
    (h : w ^ (n.log2.sqrt+1) ≤ 2^(c*(n+1))) :
    w ^ (m.log2.sqrt+1) ≤ 2^((4*c)*(m+1)) := by
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero n.log2.sqrt)).mp
  rw [← pow_mul w, Nat.mul_comm (m.log2.sqrt+1), pow_mul w]
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ = c * ((n+1)*(m.log2.sqrt+1)) := by ring
    _ ≤ c * (4*(m+1)*(n.log2.sqrt+1)) := Nat.mul_le_mul_left _ (size_ratio hn)
    _ = _ := by simp only [Nat.succ_eq_add_one]; ring

theorem ClausePrice.toPrice {k c : ℕ} {work : Form → ℕ} (h : ClausePrice k c work) :
    Price k (4*c) work := by
  intro F hw m hm
  exact pad_price ((Nat.le_add_right F.card (scope F).card).trans hm) (h F hw)

/-- The pointwise price hypothesis can also be stated at clauses plus active variables. -/
theorem queryPrice_toPrice {k c : ℕ} {work : Form → ℕ}
    (h : ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      work F ^ ((querySize F).log2.sqrt+1) ≤ 2^(c*(querySize F+1))) :
    Price k (4*c) work :=
  fun F hw _ hm => pad_price hm (h F hw)

private theorem square_succ (u : ℕ) : (u+1)^2 ≤ 4 * 2^u := by
  by_cases h : u < 4
  · have hs : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  have big : 4 ≤ u := by omega
  have hs : u*u ≤ 2^u := by
    clear h
    induction u, big using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left n hn]
  nlinarith [Nat.mul_le_mul_left u big]

theorem poly_price (m b : ℕ) :
    ((m+1)^b)^(m.log2.sqrt+1) ≤ 2^((4*b)*(m+1)) := by
  have hm : 2^m.log2 ≤ m+1 := by
    by_cases h : m = 0
    · simp [h]
    exact (Nat.log2_self_le h).trans (Nat.le_succ _)
  have hb : (m.log2+1)*(m.log2.sqrt+1) ≤ 4*(m+1) := by
    refine (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_self _) 1)).trans ?_
    rw [← sq]
    exact (square_succ _).trans (Nat.mul_le_mul_left _ hm)
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_log2_self (n := m)) b) _).trans ?_
  rw [← pow_mul 2, ← pow_mul 2]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_right_comm,show 4*b*(m+1) = 4*(m+1)*b by ring]
  exact Nat.mul_le_mul_right _ hb

/-- Absorb a fixed polynomial factor and a fixed overhead at every exact
leaf. The extra unit allows a zero-priced base operation. -/
theorem ClausePrice.withPolynomial {k c : ℕ} {base : Form → ℕ}
    (h : ClausePrice k c base) (a b : ℕ) {work : Form → ℕ}
    (hwork : ∀ F : Form, (∀ Q ∈ F, Q.card ≤ k) →
      work F ≤ (a+1)*(querySize F+1)^b*(base F+1)) :
    Price k (a + 4*b + (1 + 4*c)) work := by
  intro F hw m hm
  let z := m.log2.sqrt+1
  have hz : z ≤ m+1 :=
    Nat.add_le_add_right ((Nat.sqrt_le_self _).trans (Nat.log2_le_self _)) _
  have hbase : (base F + 1)^z ≤ 2^((1+4*c)*(m+1)) := by
    have hmax : (max 1 (base F))^z ≤ 2^((4*c)*(m+1)) := by
      rcases le_total 1 (base F) with hh | hh
      · rw [max_eq_right hh]
        exact h.toPrice F hw m hm
      · rw [max_eq_left hh, one_pow]
        exact Nat.one_le_two_pow
    calc
      _ ≤ (2*max 1 (base F))^z := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^(m+1) * 2^((4*c)*(m+1)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hz) hmax
      _ = _ := by rw [← pow_add,add_mul,one_mul]
  have hconst : (a+1)^z ≤ 2^(a*(m+1)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self z).trans
      (Nat.pow_le_pow_right Nat.one_le_two_pow hz)
  have hpoly : ((querySize F+1)^b)^z ≤ 2^((4*b)*(m+1)) :=
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) _) z).trans
      (poly_price m b)
  calc
    _ ≤ ((a+1)*(querySize F+1)^b*(base F+1))^z := Nat.pow_le_pow_left (hwork F hw) _
    _ ≤ 2^(a*(m+1)) * 2^((4*b)*(m+1)) * 2^((1+4*c)*(m+1)) := by
      rw [mul_pow,mul_pow]
      exact Nat.mul_le_mul (Nat.mul_le_mul hconst hpoly) hbase
    _ = _ := by rw [← pow_add, ← pow_add, ← add_mul, ← add_mul]

end MSP.Fast
