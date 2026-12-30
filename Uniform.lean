module

public import UniformModel
public import Rates
public import Sharp
public import Triple

@[expose] public section

/-!
# Section 5. From the doubling test to uniform work bounds

Only the width determines the choice of algorithm. The same search
and precision work for all formulas, all budgets, and all exact counters
satisfying the stated quantitative bound. The counter assumption enters
only the work estimate.
-/
namespace MSP.Fast
open Finset

variable {k R d a n A B x z K b e : ℕ} {pick : ℕ → Form → Pick} {F : Form}

/-- Sufficient numerical and correctness conditions at a single budget. -/
structure ScaleOK (d b x : ℕ) : Prop where
  pos : 1 ≤ x
  low : 2 ≤ D d x
  high : D d x ≤ x
  balance : D d x ^ (2*(d+1)) ≤ u x * v x ^ 2
  logBound : D d x ≤ 2^v x
  fits : b * energy d x ≤ x

theorem all_budgets (k d b : ℕ) : ∃ A, ∀ B, ScaleOK d b (scale k A B) := by
  obtain ⟨M,hm⟩ := eventual d 1
  obtain ⟨N,hn⟩ := energy_small d b
  refine ⟨M+N, fun B => ?_⟩
  obtain ⟨h,hd,_,hu,hp,hl⟩ := hm (scale k (M+N) B) (by unfold scale; omega)
  exact ⟨h,hd,hu,hp,hl,hn _ (by unfold scale; omega)⟩

theorem energy_covers (d x : ℕ) : x * v x ≤ energy d x * D d x := by
  rw [mul_comm (energy d x), energy]
  exact (Nat.lt_mul_div_succ _ (show 0 < D d x by unfold D; positivity)).le

theorem ScaleOK.input_bound (h : ScaleOK d b x) : x ≤ 2^(2 * energy d x) := by
  have hv : 1 ≤ v x := Nat.succ_pos _
  have hc := energy_covers d x
  have he : v x ≤ energy d x := by
    apply Nat.le_of_mul_le_mul_left _ h.pos
    exact hc.trans ((Nat.mul_le_mul_left _ h.high).trans_eq (mul_comm ..))
  calc
    _ ≤ energy d x * D d x := (Nat.le_mul_of_pos_right _ hv).trans hc
    _ ≤ 2^(energy d x) * 2^(energy d x) :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (h.logBound.trans (Nat.pow_le_pow_right (by decide) he))
    _ = _ := by rw [← pow_add,two_mul]

/-- Correctness uses the exact number of discarded leaves. We bound that
number by the total number of leaves only to prove termination at the cap. -/
theorem cap_passes {p : Policy k z R} (hd : 2 ≤ z) (sel : ValidSelector p (pick z))
    (hb : 1 ≤ B) (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ range n)
    (hbudget : 2^k * B ≤ 2^x) (hx : 1 ≤ x)
    (hl : (estimate pick z (2^steps k x) F).leaves ≤ 2^x) :
    passes k B pick z F (steps k x) = true := by
  let j := steps k x
  have he := ((discarded_spec (K := 2^j) hd sel hw hn).1).trans hl
  rw [passes,decide_eq_true_eq]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (q_range k).1 (q_range k).2 (cutoff_bounds hx).1)
      (Nat.cast_nonneg _)).trans ?_
  exact precision_error (k := k) (by positivity) hbudget he

/-- The successful trial is the first passing one. Its error is bounded
by the discarded mass and it uses the original variance rescaling. -/
theorem run_spec {p : Policy k (D d (scale k A B)) R}
    (hd : 2 ≤ D d (scale k A B)) (sel : ValidSelector p (pick (D d (scale k A B))))
    (hb : 1 ≤ B) (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ range n)
    (hpass : passes k B pick (D d (scale k A B)) F (steps k (scale k A B)) = true) :
    let i := index pick k d A B F
    let t := passes k B pick (D d (scale k A B)) F
    i ≤ steps k (scale k A B) ∧ t i = true ∧ (∀ j < i, t j = false) ∧
    Accurate k n B F (run pick k d A B F) := by
  let i := index pick k d A B F
  let z := D d (scale k A B)
  obtain ⟨_,hi,ok,prev⟩ := stopped _ _ hpass
  have ht : passes k B pick z F i = true := ok
  rw [passes,decide_eq_true_eq] at ht
  have cert := solve_cert (K := 2^i) hd (fun _ => rfl) sel pack_valid hw hn
  have ha := (discarded_spec (K := 2^i) hd sel hw hn).2.trans ht
  refine ⟨hi,ok,prev,cert.nonneg,cert.low,ha.trans ?_,ha,solve_variance hb hw hn cert ha⟩
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.le_mul_of_pos_left B (Nat.one_le_two_pow (n := k))

/-- A per-trial estimate summed over the entire doubling run. This also
pays for a second pass and polynomial-size integer bookkeeping. -/
theorem total_bound {c : ℕ} {work : Form → ℕ} (hs : ScaleOK d b (scale k A B))
    (ht : ∀ i ≤ steps k (scale k A B),
      tally work pick (D d (scale k A B)) (2^i) F ≤
        (F.card+1)*2^(c*energy d (scale k A B))) :
    cost work pick k d A B F ≤
      (F.card+1)*2^((4*2^k+2+2+(2+c+6))*energy d (scale k A B)) := by
  let x := scale k A B
  let e := energy d x
  let s := F.card + 1
  have he : 1 ≤ e := Nat.succ_pos _
  have hx : x ≤ 2^(2*e) := hs.input_bound
  have hj : steps k x + 1 ≤ 2^((4*2^k+2+2)*e) := by
    have h0 : steps k x ≤ (4*2^k)*x :=
      Nat.lt_two_pow_self.le.trans (cutoff_bounds hs.pos).2
    have h1 : steps k x + 1 ≤ (4*2^k+2)*x := by
      rw [add_mul]; have h := hs.pos; unfold x at *; omega
    rw [add_mul (4*2^k+2), pow_add]
    exact h1.trans (Nat.mul_le_mul (absorb _ he) hx)
  have hh : (x+1)^2 ≤ 2^(6*e) := by
    have h₂ : x + 1 ≤ 2^(3*e) := by
      have : 2*e+1 ≤ 3*e := by omega
      apply le_trans _ (Nat.pow_le_pow_right (by decide) this)
      rw [pow_succ]; have hp := hs.pos; unfold x at *; omega
    exact (Nat.pow_le_pow_left h₂ 2).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have per (i : ℕ) (hi : i ∈ range (steps k x + 1)) :
      2 * tally work pick (D d x) (2^i) F + (x+1)^2 ≤ s*2^((2+c+6)*e) := by
    have h := ht i (Nat.le_of_lt_succ (mem_range.mp hi))
    have hw : tally work pick (D d x) (2^i) F ≤ s*2^(c*e) := h
    have h₁ : s*2^(c*e) ≤ s*2^(c*e)*2^(6*e) := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    have h₂ : 2^(6*e) ≤ s*2^(c*e)*2^(6*e) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) Nat.one_le_two_pow)
    have h₃ : 3 ≤ (2:ℕ)^(2*e) :=
      le_trans (by decide : 3 ≤ (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ ≤ 3 * (s*2^(c*e)*2^(6*e)) := by omega
      _ ≤ 2^(2*e) * (s*2^(c*e)*2^(6*e)) := Nat.mul_le_mul_right _ h₃
      _ = _ := by simp only [add_mul,pow_add]; ring
  unfold cost
  refine (sum_le_sum per).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (Nat.mul_le_mul_right _ hj).trans_eq ?_
  change _ = s*2^((4*2^k+2+2+(2+c+6))*e)
  rw [add_mul (4*2^k+2+2),pow_add]
  ring


-- BEGIN CHALLENGE DEFINITIONS
/-- The search stops at the first passing cutoff. These clauses apply
independently of any work bound for the exact leaf counter. -/
def Success (pick : ℕ → Form → Pick) (k d A B n : ℕ) (F : Form) : Prop :=
  let i := index pick k d A B F
  let t := passes k B pick (D d (scale k A B)) F
  i ≤ steps k (scale k A B) ∧ t i = true ∧ (∀ j < i, t j = false) ∧
    Accurate k n B F (run pick k d A B F)
-- END CHALLENGE DEFINITIONS

/-- One polynomial bound for the path lengths and peak sizes. The base
coefficient a is separate so the degree 3 is retained at width three. -/
theorem family (k R a d : ℕ) (pick : ℕ → Form → Pick)
    (pol : ∀ z, 2 ≤ z → Policy k z R)
    (sel : ∀ z hz, ValidSelector (pol z hz) (pick z))
    (poly : ∀ z hz, slots (pol z hz) ≤ a*z^d) :
    ∃ A : ℕ, (∀ B, 2 ≤ D d (scale k A B) ∧ D d (scale k A B) ≤ scale k A B) ∧
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
        scope F ⊆ range n → Success pick k d A B n F) ∧
      ∀ (c : ℕ) (work : Form → ℕ), Price k c work →
        ∃ L : ℕ, ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) →
          scope F ⊆ range n →
          cost work pick k d A B F ≤ (F.card+1)*2^(L * energy d (scale k A B)) := by
  let P := 4*2^k
  obtain ⟨b,rate⟩ := tree_bound a d (k*R) P
  obtain ⟨A,good⟩ := all_budgets k d b
  have trees (B : ℕ) (i : ℕ) (hi : i ≤ steps k (scale k A B))
      (n : ℕ) (F : Form) (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ range n) :
      (estimate pick (D d (scale k A B)) (2^i) F).leaves ≤
        2^(b * energy d (scale k A B)) := by
    have h := good B
    have cert := solve_cert (K := 2^i) h.low (fun _ => rfl) (sel _ h.low) pack_valid hw hn
    exact rate _ _ _ _ _ _ _ h.pos (Nat.succ_pos _) h.low h.high h.logBound
      (energy_covers d _) (poly _ h.low)
      ((Nat.pow_le_pow_right (by decide) hi).trans (cutoff_bounds h.pos).2) cert.paths
  refine ⟨A,fun B => ⟨(good B).low,(good B).high⟩,?_,?_⟩
  · intro B hb n F hw hn
    have h := good B
    apply run_spec h.low (sel _ h.low) hb hw hn
    exact cap_passes h.low (sel _ h.low) hb hw hn (scaled_budget k A B) h.pos
      ((trees B _ le_rfl n F hw hn).trans (Nat.pow_le_pow_right (by decide) h.fits))
  intro c work hp
  let W := (1+k)*a*P + 1
  let t := 2*scanFactor k+1+b+c*(2*W)
  refine ⟨4*2^k+2+2+(2+t+6),?_⟩
  intro B _ n F hw hn
  have h := good B
  let x := scale k A B
  let z := D d x
  have valid : ValidSelector (pol z h.low) (pick z) := sel _ h.low
  apply total_bound (c := t) h
  intro i hi
  have cert := solve_cert (K := 2^i) h.low (fun _ => rfl) valid pack_valid hw hn
  have hK : 2^i ≤ P*x := (Nat.pow_le_pow_right (by decide) hi).trans (cutoff_bounds h.pos).2
  have hpeak : (estimate pick z (2^i) F).peak ≤ W * D d x ^ d * x := by
    refine cert.peak.trans ?_
    unfold queryFactor
    calc
      _ ≤ ((1+k)*(a*z^d))*(P*x) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (poly z h.low)) hK
      _ = ((1+k)*a*P)*z^d*x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have bill := price_bound hp h.pos (energy_covers d _) h.balance W (Nat.succ_pos _)
  exact (capped_tally valid _ hw _ _ bill hpeak).trans
    (tally_exponent (Nat.succ_pos _) (trees B i hi n F hw hn) cert.tree)

end MSP.Fast
