module

public import Reverse

@[expose] public section

/-!
# Section 5. A qualitative forward implication by parallel simulation

A second proof of the uniform subpower estimate only uses a qualitative
subexponential bound on the price of an exact query. It does not need a
computable modulus for that bound. Each pair (D,A) specifies an independent
copy of the Section 4 algorithm. Every round gives each copy one unit of
structural work. A completed copy can be used if its leaf count passes the
error test. There is also one fixed, always valid Section 4 copy.

As in the original cost model, a scan costs its record count plus one and
an exact leaf pays its supplied price. The local completion clock includes
one extra step for the error test. The definitions below specify the winner
by its finish time. The round-robin implementation only observes responses
already available by that round, as proved in `first_response`.
-/
namespace MSP.Race
open Finset

-- BEGIN CHALLENGE DEFINITIONS
/-- The first coordinate is D and the second is the offset A. -/
abbrev Entry := ℕ × ℕ

/-- A fixed fallback plus a square of indices given by the bit length of B. -/
def grid (base : Entry) (B : ℕ) : Finset Entry :=
  insert base (((range (B.log2+1)) ×ˢ (range (B.log2+1))).image
    (fun p => (p.1 + 2,p.2 + 1)))

/-- The copy indexed by p uses the original signed sunflower algorithm. -/
def trial (k B : ℕ) (F : Form) (p : Entry) : Output :=
  estimate (pickStrong k) p.1 (cutoff k p.2 B) F

/-- Number of rounds until a given copy finishes its test. -/
def finish (work : Form → ℕ) (k B : ℕ) (F : Form) (p : Entry) : ℕ :=
  tally work (pickStrong k) p.1 (cutoff k p.2 B) F + 1

/-- The fallback has a separate proof of accuracy. Other copies have to
pass a computable test on the number of leaves. -/
def qualified (base : Entry) (k B : ℕ) (F : Form) : Finset Entry :=
  (grid base B).filter fun p => p = base ∨
    ((trial k B F p).leaves:ℚ) * (1 - 1 / (2:ℚ)^k)^(cutoff k p.2 B) ≤
      1 / (↑(2^k*B : ℕ):ℚ)

/-- The round of the first accepted response. -/
def rounds (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) : ℕ :=
  let times := (qualified base k B F).image (finish work k B F)
  if h : times.Nonempty then times.min' h else 0

/-- Valid responses available by the end of round r. -/
def responses (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) (r : ℕ) :
    Finset ℚ :=
  ((qualified base k B F).filter (fun p => finish work k B F p ≤ r)).image
    (fun p => (trial k B F p).value)

/-- Use the smallest answer to break ties in the first successful round. -/
def answer (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) : ℚ :=
  let s := responses base work k B F (rounds base work k B F)
  if h : s.Nonempty then s.min' h else 0

/-- Charge a full unit to every copy each round, even to those already stopped. -/
def raceWork (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) : ℕ :=
  (grid base B).card * rounds base work k B F
-- END CHALLENGE DEFINITIONS

variable {base p : Entry} {work : Form → ℕ} {k B n : ℕ} {F : Form}

theorem fallback : base ∈ qualified base k B F :=
  mem_filter.mpr ⟨mem_insert_self _ _, Or.inl rfl⟩

private theorem clock_spec (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) :
    (∃ p ∈ qualified base k B F, finish work k B F p = rounds base work k B F) ∧
    ∀ p ∈ qualified base k B F, rounds base work k B F ≤ finish work k B F p := by
  let S := (qualified base k B F).image (finish work k B F)
  have hs : S.Nonempty := ⟨_,mem_image_of_mem _ fallback⟩
  have he : rounds base work k B F = S.min' hs := dite_eq_left hs
  rw [he]
  exact ⟨mem_image.mp (S.min'_mem hs), fun p hp =>
    S.min'_le _ (mem_image_of_mem _ hp)⟩

/-- No answer was available at any earlier clock tick. The returned answer
is available at the stopping tick. -/
theorem first_response (base : Entry) (work : Form → ℕ) (k B : ℕ) (F : Form) :
    (∀ r < rounds base work k B F, responses base work k B F r = ∅) ∧
    answer base work k B F ∈ responses base work k B F (rounds base work k B F) := by
  obtain ⟨⟨p,hp,he⟩,least⟩ := clock_spec base work k B F
  constructor
  · intro r hr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨q,hq,_⟩ := mem_image.mp ha
    obtain ⟨hq',ht⟩ := mem_filter.mp hq
    exact hr.not_ge ((least q hq').trans ht)
  · let S := responses base work k B F (rounds base work k B F)
    have hs : S.Nonempty :=
      ⟨_, mem_image_of_mem _ (mem_filter.mpr ⟨hp,he.le⟩)⟩
    have h : answer base work k B F = S.min' hs := dite_eq_left hs
    exact h.symm ▸ S.min'_mem hs

private theorem pass {p : Entry} (hp : p ∈ qualified base k B F) (h : p ≠ base) :
    2 ≤ p.1 ∧ ((trial k B F p).leaves:ℚ) * q k ^ (cutoff k p.2 B) ≤
      1 / (↑(2^k*B : ℕ):ℚ) := by
  obtain ⟨hg,ht⟩ := mem_filter.mp hp
  refine ⟨?_,ht.resolve_left h⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp ((mem_insert.mp hg).resolve_left h)
  simp

private def Good (k : ℕ) (base : Entry) (C : ℕ) : Prop :=
  2 ≤ base.1 ∧ 1 ≤ base.2 ∧ 1 ≤ C ∧
    ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
      Guarantee 1 C B n F (trial k B F base)

private theorem get_good (k : ℕ) (hk : 1 ≤ k) : ∃ base C, Good k base C := by
  obtain ⟨D,A,C,hd,ha,hc,h⟩ := strong_msp k 1 hk le_rfl
  refine ⟨(D,A),C,hd,ha,hc,fun B hb => ?_⟩
  obtain ⟨K,rfl,_,_,main⟩ := h B hb
  exact main

private theorem accurate {C : ℕ} (hk : 1 ≤ k) (g : Good k base C)
    (hb : 1 ≤ B) (hw : ∀ Q ∈ F, Q.card ≤ k) (hn : scope F ⊆ range n) :
    let a := answer base work k B F
    0 ≤ a ∧ a ≤ mass n F ∧ mass n F - a ≤ 1/(B:ℚ) ∧
      (mass n F - a)^2 ≤ mass n F * (1-mass n F)/(B:ℚ) := by
  obtain ⟨p,hp,he⟩ := mem_image.mp (first_response base work k B F).2
  dsimp only
  rw [← he]
  by_cases heq : p = base
  · subst p
    have cert := g.2.2.2 B hb n F hw hn
    exact ⟨cert.nonneg,cert.lower,cert.additive,cert.msp⟩
  obtain ⟨hd,ht⟩ := pass (mem_filter.mp hp).1 heq
  have cert : Cert (strongPolicy k p.1 hk hd) n (cutoff k p.2 B) 0 0 F (trial k B F p) :=
    solve_cert hd (fun _ => rfl) (pickStrong_spec k p.1 hk hd) pack_valid hw hn
  have add := cert.error.trans ht
  refine ⟨cert.nonneg,cert.low,?_,solve_variance hb hw hn cert add⟩
  exact add.trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide : (0:ℕ) < 2) (n := k))))

private theorem grid_le (base : Entry) (B : ℕ) :
    (grid base B).card ≤ (B.log2+2)^2 := by
  refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
  rw [card_product,card_range]
  nlinarith

private theorem linear_poly (t n : ℕ) :
    (n+2)^t ≤ (2*t+2)^t * 2^n := by
  induction n with
  | zero => simp only [zero_add, pow_zero, mul_one]; exact Nat.pow_le_pow_left (by omega) _
  | succ n ih =>
    by_cases h : 2*t ≤ n+2
    · have h' := short_power (by omega : 1 ≤ n+2) h
      rw [show n+1+2 = n+2+1 by omega, pow_succ]
      exact h'.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))
    · exact (Nat.pow_le_pow_left (by omega : n+1+2 ≤ 2*t+2) _).trans
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)

private theorem grid_power (base : Entry) (t : ℕ) {B : ℕ} (hb : 1 ≤ B) :
    (grid base B).card^(2*t) ≤ (2*(2*(2*t))+2)^(2*(2*t)) * B := by
  refine (Nat.pow_le_pow_left (grid_le base B) (2*t)).trans ?_
  rw [← pow_mul]
  exact (linear_poly _ _).trans (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega)))

private theorem enter {C t D A : ℕ} (hd : 2 ≤ D) (ha : 1 ≤ A)
    (ht : 1 ≤ t) (hB : 2^(D+A) + C ≤ B)
    (g : Guarantee t C B n F (trial k B F (D,A))) :
    (D,A) ∈ qualified base k B F := by
  have b : 1 ≤ B := by have h : 1 ≤ (2:ℕ)^(D+A) := Nat.one_le_two_pow; omega
  have hg : D + A ≤ B.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  refine mem_filter.mpr ⟨mem_insert.mpr (Or.inr (mem_image.mpr ?_)), Or.inr ?_⟩
  · exact ⟨(D-2,A-1),mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_range.mpr (by dsimp; omega)⟩, by dsimp; congr 1 <;> omega⟩
  · let l := (trial k B F (D,A)).leaves
    let X := (2^k*B : ℕ).log2 + A
    have hl : l ≤ B := by
      apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
      calc
        l^2 ≤ l^(2*t) := by
          by_cases h : l = 0
          · simp [h,show 0 < 2*t by omega]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ C*B := g.leaves
        _ ≤ B^2 := by rw [sq]; exact Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans hB)
    have hB₂ : B ≤ 2^k*B := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    have hX : 2^k*B ≤ 2^X := Nat.lt_log2_self.le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold X; omega))
    exact precision_error (k := k) (by omega) hX (hl.trans (hB₂.trans hX))

/-- The fallback has linear dependence on the budget in the structural work
model. We use it to cover the finite prefix before another copy qualifies. -/
private theorem base_bound {C : ℕ} (hk : 1 ≤ k) (g : Good k base C)
    {f : ℕ → ℕ} (hf : SubexpCharge f)
    (bill : ∀ Q m, querySize Q ≤ m → work Q ≤ f m) :
    ∃ a : ℕ, ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
      (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
        finish work k B F base ≤ a*(F.card+1)*B := by
  obtain ⟨d,_,h⟩ := cost_with_scans (t := 1) le_rfl g.2.2.1 hf (scanFactor k)
  refine ⟨2*d+1,fun B hb n F hw hn => ?_⟩
  let y := trial k B F base
  let S := F.card+1
  have cert := g.2.2.2 B hb n F hw hn
  have logM : B.log2 ≤ (2*B).log2 := by
    rw [Nat.log2_two_mul (by omega)]
    omega
  have hc : y.calls ≤ 2*y.leaves := by
    have h₁ : y.calls+1 = 2*y.leaves := cert.calls
    omega
  have ht := tally_bound (work := work) (pick := pickStrong k)
    (pickStrong_spec k base.1 hk g.1) (cutoff k base.2 B) hw f bill
  have h₂ := h (2*B) (by omega) S y.leaves y.peak (Nat.succ_pos _)
    (cert.leaves.trans (Nat.mul_le_mul_left _ (by omega)))
    (cert.peak.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right logM _)))
  rw [pow_one, pow_one] at h₂
  have h₃ : charge (scanFactor k) S f y ≤ d*S*(2*B) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _).trans h₂
  calc
    _ ≤ d*S*(2*B) + S*B := Nat.add_le_add (ht.trans h₃) (Nat.mul_pos (Nat.succ_pos _) hb)
    _ = _ := by unfold S; ring

private theorem clock_power {C : ℕ} (hk : 1 ≤ k) (g : Good k base C)
    {f : ℕ → ℕ} (hf : SubexpCharge f)
    (bill : ∀ Q m, querySize Q ≤ m → work Q ≤ f m)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
      (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
        (rounds base work k B F)^t ≤ c*(F.card+1)^t*B := by
  obtain ⟨a,ha⟩ := base_bound hk g hf bill
  obtain ⟨D,A,C',d,hd,hA,_,hd',spec⟩ := strong_work k t hk ht work f hf bill
  let T := 2^(D+A) + C'
  have hp : 1 ≤ 2^t*d := Nat.mul_pos Nat.one_le_two_pow hd'
  refine ⟨(a*T)^t + 2^t*d, by omega, fun B hb n F hw hn => ?_⟩
  have least := (clock_spec base work k B F).2
  rcases le_total B T with small|big
  · have h := (least base fallback).trans (ha B hb n F hw hn)
    calc
      _ ≤ (a*(F.card+1)*T)^t := Nat.pow_le_pow_left
        (h.trans (Nat.mul_le_mul_left _ small)) _
      _ = (a*T)^t * (F.card+1)^t := by rw [mul_right_comm a, mul_pow]
      _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans
        (Nat.le_mul_of_pos_right _ hb)
  · obtain ⟨K,rfl,_,_,spec'⟩ := spec B hb
    obtain ⟨cert,hcost⟩ := spec' n F hw hn
    have hpass := enter (base := base) hd hA ht big cert
    let w := tally work (pickStrong k) D (cutoff k A B) F
    have hw₁ : 1 ≤ w := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    have hw₂ : rounds base work k B F ≤ 2*w :=
      (least (D,A) hpass).trans (show w + 1 ≤ 2*w by omega)
    calc
      _ ≤ (2*w)^t := Nat.pow_le_pow_left hw₂ _
      _ ≤ 2^t * (d*(F.card+1)^t*B) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hcost
      _ = (2^t*d)*(F.card+1)^t*B := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

private theorem uniform_powers {C : ℕ} (hk : 1 ≤ k) (g : Good k base C)
    {f : ℕ → ℕ} (hf : SubexpCharge f)
    (bill : ∀ Q m, querySize Q ≤ m → work Q ≤ f m)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
      (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
        (raceWork base work k B F)^t ≤ c*(F.card+1)^t*B := by
  obtain ⟨d,hd,h⟩ := clock_power hk g hf bill (2*t) (by omega)
  let a := (2*(2*(2*t))+2)^(2*(2*t))
  have ha : 1 ≤ a := Nat.pow_pos (by omega)
  have hp : 1 ≤ a*d := Nat.mul_pos ha hd
  refine ⟨a*d,hp,fun B hb n F hw hn => ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul, mul_comm t, raceWork, mul_pow]
  calc
    _ ≤ (a*B)*(d*(F.card+1)^(2*t)*B) :=
      Nat.mul_le_mul (grid_power base t hb) (h B hb n F hw hn)
    _ = (a*d)*((F.card+1)^t*B)^2 := by rw [mul_comm 2 t,pow_mul]; ring
    _ ≤ (a*d)^2*((F.card+1)^t*B)^2 :=
      Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_of_pos_left _ hp)
    _ = _ := by rw [← mul_pow,← mul_assoc]

/-- Turn simultaneous bounds on all positive powers into a single subpower
envelope. Only this analysis uses a least bound, never the estimator. -/
private theorem envelope (k : ℕ) (w : ℕ → Form → ℕ)
    (h : ∀ t : ℕ, 1 ≤ t → ∃ c : ℕ, 1 ≤ c ∧ ∀ B : ℕ, 1 ≤ B →
      ∀ (n : ℕ) (F : Form), (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
        (w B F)^t ≤ c*(F.card+1)^t*B) :
    ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
    ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
      (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n → w B F ≤ (F.card+1)*g B := by
  classical
  let P := fun B m : ℕ => 1 ≤ B → ∀ (n : ℕ) (F : Form),
    (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n → w B F ≤ (F.card+1)*m
  have hex (B : ℕ) : ∃ m, P B m := by
    obtain ⟨c,_,hc⟩ := h 1 le_rfl
    refine ⟨c*B,fun hb n F hw hn => ?_⟩
    simpa only [pow_one, mul_assoc, Nat.mul_left_comm c] using hc B hb n F hw hn
  let g := fun B => Nat.find (hex B)
  refine ⟨g,?_,fun B => Nat.find_spec (hex B)⟩
  intro t ht
  obtain ⟨c,hc,spec⟩ := h t ht
  have hp : 1 ≤ 2^t*c := Nat.mul_pos Nat.one_le_two_pow hc
  refine ⟨2^t*c,hp,fun B hb => ?_⟩
  by_cases hg : g B ≤ 1
  · exact (Nat.pow_le_pow_left hg _).trans (by rw [one_pow]; exact Nat.mul_pos hp hb)
  have tight : (g B - 1)^t ≤ c*B := by
    by_contra! hbig
    apply Nat.find_min (hex B) (show g B - 1 < g B by omega)
    intro hb' n F hw hn
    apply (Nat.pow_le_pow_iff_left (by omega : t ≠ 0)).mp
    rw [mul_pow]
    exact (spec B hb' n F hw hn).trans
      (le_trans (by rw [Nat.mul_comm c, mul_assoc])
        (Nat.mul_le_mul_left _ hbig.le))
  calc
    _ ≤ (2 * (g B-1))^t := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^t*(c*B) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ tight
    _ = _ := by rw [mul_assoc]

/-- Qualitative forward reduction. One fallback pair, independent of the
budget, exponent and price bound, suffices. The timer is determined by
actual structural work and does not use the envelope f. -/
theorem uniform (k : ℕ) (hk : 1 ≤ k) :
    ∃ base : Entry, 2 ≤ base.1 ∧ 1 ≤ base.2 ∧ ∀ work : Form → ℕ,
      (∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
        (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
        let a := answer base work k B F
        0 ≤ a ∧ a ≤ mass n F ∧ mass n F - a ≤ 1 / (B:ℚ) ∧
          (mass n F - a)^2 ≤ mass n F * (1-mass n F)/(B:ℚ)) ∧
      (∀ f : ℕ → ℕ, SubexpCharge f →
        (∀ Q m, querySize Q ≤ m → work Q ≤ f m) →
        ∃ g : ℕ → ℕ, Reverse.Subpower g ∧
          ∀ B : ℕ, 1 ≤ B → ∀ (n : ℕ) (F : Form),
            (∀ Q ∈ F, Q.card ≤ k) → scope F ⊆ range n →
            raceWork base work k B F ≤ (F.card+1)*g B) := by
  obtain ⟨b,C,good⟩ := get_good k hk
  refine ⟨b,good.1,good.2.1,fun work => ⟨?_,?_⟩⟩
  · exact fun _ hb _ _ hw hn => accurate hk good hb hw hn
  · intro f hf bill
    exact envelope k (raceWork b work k) (uniform_powers hk good hf bill)

/-- The price of a higher-width query can never affect any trial. -/
private theorem finish_eq (hk : 1 ≤ k) (hp : 2 ≤ p.1) (hw : ∀ Q ∈ F, Q.card ≤ k)
    {w : Form → ℕ} (h : ∀ G : Form, (∀ Q ∈ G, Q.card ≤ k) → work G = w G) :
    finish work k B F p = finish w k B F p := by
  let sel := pickStrong k p.1
  let K := cutoff k p.2 B
  have aux (fuel : ℕ) (G : Form) (red : Reduced G) (clean : ∀ Q ∈ G, Clean Q)
      (wid : ∀ Q ∈ G, Q.card ≤ k) :
      tallyAux work sel K fuel G = tallyAux w sel K fuel G := by
    induction fuel generalizing G with
    | zero => rfl
    | succ fuel ih =>
      rw [tallyAux,tallyAux]
      split
      · rfl
      split
      · rfl
      split
      · rfl
      have hs := pickStrong_spec k p.1 hk hp G red clean wid
      cases hsel : sel G with
      | none => simp only [h G wid]
      | some v =>
        obtain ⟨A,C,c⟩ := v
        change pickStrong k p.1 G = _ at hsel
        rw [hsel] at hs
        obtain ⟨s,_,_,_⟩ := hs
        have hi (b : Bool) := ih (child G A C b) (s.child_reduced b)
          (s.child_clean b) (s.child_width b wid)
        simp only [hi]
  unfold finish tally
  rw [aux (occurrences F + 1) (normalize F) (normalize_reduced F) (normalize_clean F)
    (fun Q hQ => hw Q (normalize_sub F hQ))]

private theorem raceWork_eq (hk : 1 ≤ k) (hd : 2 ≤ base.1) (hw : ∀ Q ∈ F, Q.card ≤ k)
    {w : Form → ℕ} (h : ∀ G : Form, (∀ Q ∈ G, Q.card ≤ k) → work G = w G) :
    raceWork base work k B F = raceWork base w k B F := by
  have hq (p : Entry) (hp : p ∈ qualified base k B F) :
      finish work k B F p = finish w k B F p := by
    apply finish_eq hk _ hw h
    by_cases he : p = base
    · exact he.symm ▸ hd
    exact (pass hp he).1
  have he : rounds base work k B F = rounds base w k B F := by
    obtain ⟨⟨p,hp,ep⟩,ap⟩ := clock_spec base work k B F
    obtain ⟨⟨q,hq',eq⟩,aq⟩ := clock_spec base w k B F
    exact Nat.le_antisymm ((ap q hq').trans_eq ((hq q hq').trans eq))
      ((aq p hp).trans_eq ((hq p hp).symm.trans ep))
  rw [raceWork,raceWork,he]

/-- Any pointwise subexponential bound can be replaced by a monotone
envelope of the same growth class. -/
theorem prefix_max {f : ℕ → ℕ} (hf : SubexpCharge f) :
    SubexpCharge (fun m => (range (m+1)).sup f) := by
  intro t ht
  obtain ⟨c,hc,h⟩ := hf t ht
  refine ⟨c,hc,fun m => ?_⟩
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup (range (m+1)) ⟨m,mem_range.mpr (by omega)⟩ f
  change (range (m+1)).sup f ^ t ≤ c * 2^m
  rw [he]
  exact (h i).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi))))

/-- The qualitative reduction needs the price bound only at the actual size
of each width-k query. No monotonicity or effective rate is required. -/
theorem uniform_width (k : ℕ) (hk : 1 ≤ k) :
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
  obtain ⟨b,hd,ha,run⟩ := uniform k hk
  refine ⟨b,hd,ha,fun w => ⟨(run w).1,?_⟩⟩
  intro f hf bill
  let w' := fun G : Form => if ∀ Q ∈ G, Q.card ≤ k then w G else 0
  have he (G : Form) (hw : ∀ Q ∈ G, Q.card ≤ k) : w G = w' G := (ite_eq_left hw).symm
  have hb (G : Form) (m : ℕ) (hm : querySize G ≤ m) : w' G ≤ (range (m+1)).sup f := by
    by_cases hw : ∀ Q ∈ G, Q.card ≤ k
    · rw [← he G hw]
      exact (bill G hw).trans (le_sup (f := f) (mem_range.mpr (Nat.lt_succ_of_le hm)))
    simp [w',hw]
  obtain ⟨g,hg,bound⟩ := (run w').2 _ (prefix_max hf) hb
  exact ⟨g,hg,fun B hB n F hw hn =>
    (raceWork_eq hk hd hw he).trans_le (bound B hB n F hw hn)⟩

end MSP.Race
