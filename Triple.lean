module

public import MSP

@[expose] public section

/-!
# The width-three selector of Section 5

Binary clauses have priority. At width three we scan pairs of literals before
single literals, so the second step of the pigeonhole argument is already
accounted for if we get to the single-literal case. Every choice uses petals
on disjoint variable sets. Thresholds refer to signed literals.
-/

-- BEGIN selector
namespace MSP.Triple
open Finset

/-- Clauses of the given width containing the proposed core. -/
def group (F : Form) (j : ℕ) (C : Clause) :=
  F.filter (fun Q => Q.card = j ∧ C ⊆ Q)

/-- Signed cores of size i occurring more than b times at width j. -/
def hot (F : Form) (j i b : ℕ) : Form :=
  (F.biUnion fun Q => Q.powerset).filter
    (fun S => S.card = i ∧ b < (group F j S).card)

/-- Use the same deterministic order as the original sunflower algorithm. -/
def first (S : Form) : Clause := (orderedClauses S).headD ∅

/-- Truncate the greedy packing to exactly h petals. -/
def select (F : Form) (j h : ℕ) (C : Clause) : Pick :=
  some (firstClauses (greedy (group F j C) C) h, C, j)

/-- Require D petals at residual width one and D² at residual width two. -/
def pick (D : ℕ) (F : Form) : Pick :=
  if (hot F 2 1 (2*D)).Nonempty then
    select F 2 D (first (hot F 2 1 (2*D)))
  else if (hot F 3 2 (2*D)).Nonempty then
    select F 3 D (first (hot F 3 2 (2*D)))
  else if (hot F 3 1 (8*D^3-1)).Nonempty then
    select F 3 (D^2) (first (hot F 3 1 (8*D^3-1)))
  else none

end MSP.Triple
-- END selector

namespace MSP.Triple
open Finset

variable {D j i b : ℕ} {F : Form} {C : Clause}

theorem first_mem {S : Form} (h : S.Nonempty) : first S ∈ S := by
  apply mem_orderedClauses.mp
  have hlen : 0 < (orderedClauses S).length := by
    rw [orderedClauses_length]
    exact card_pos.mpr h
  unfold first
  cases he : orderedClauses S with
  | nil => simp [he] at hlen
  | cons _ _ => simp

theorem first_hot (h : (hot F j i b).Nonempty) :
    (first (hot F j i b)).card = i ∧ b < (group F j (first (hot F j i b))).card :=
  (mem_filter.mp (first_mem h)).2

theorem below (h : ¬ (hot F j i b).Nonempty) (hc : C.card = i) :
    deg F j C ≤ b := by
  by_contra! hn
  obtain ⟨Q,hQ⟩ := card_pos.mp (show 0 < (group F j C).card from
    (Nat.zero_le b).trans_lt hn)
  obtain ⟨hf,_,sub⟩ := mem_filter.mp hQ
  exact h ⟨C,mem_filter.mpr ⟨mem_biUnion.mpr ⟨Q,hf,mem_powerset.mpr sub⟩,hc,hn⟩⟩

/-- A signed extension of the core cannot occur too often. Maximality of
the greedy packing then supplies the required number of disjoint petals. -/
theorem large_packing {r h t : ℕ} (hr : 0 < r) (hc : C.card + r = j)
    (ht : 0 < t) (many : 2*(r*h)*t ≤ (group F j C).card)
    (next : ∀ S : Clause, S.card = C.card+1 → deg F j S ≤ t) :
    h ≤ (greedy (group F j C) C).card := by
  by_contra! small
  have size (Q) (hQ : Q ∈ group F j C) : (Q \ C).card = r := by
    obtain ⟨_,he,hs⟩ := mem_filter.mp hQ
    rw [card_sdiff_of_subset hs]
    omega
  let U := greedyVars (group F j C) C
  obtain ⟨hu,hit⟩ := greedyVars_spec (group F j C) C r (fun Q hQ => (size Q hQ).le)
    (fun Q hQ => card_pos.mp (by rw [size Q hQ]; exact hr))
  have hU := hu.trans_lt (Nat.mul_lt_mul_of_pos_left small hr)
  obtain ⟨_,hout,hfreq⟩ := StrongSearch.most_frequent C (group F j C) U t hit
    ((Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hU (by decide : 0 < 2)) ht).trans_le many)
  let l := StrongSearch.most (group F j C) (StrongSearch.signed U \ C)
  apply (Nat.not_le_of_lt hfreq)
  refine le_trans ?_ (next (insert l C) (card_insert_of_notMem hout))
  apply card_le_card
  intro Q hQ
  obtain ⟨hQ,hl⟩ := mem_filter.mp hQ
  obtain ⟨hf,he,hs⟩ := mem_filter.mp hQ
  exact mem_filter.mpr ⟨hf,he,insert_subset hl hs⟩

theorem one_packing (hc : C.card + 1 = j) (many : 2*D < (group F j C).card) :
    D ≤ (greedy (group F j C) C).card := by
  apply large_packing (t := 1) (by decide) hc (by decide) (by simpa using many.le)
  intro S hs
  apply card_le_one.mpr
  intro P hP Q hQ
  obtain ⟨_,hp,sp⟩ := mem_filter.mp hP
  obtain ⟨_,hq,sq⟩ := mem_filter.mp hQ
  exact (eq_of_subset_of_card_le sp (by omega)).symm.trans
    (eq_of_subset_of_card_le sq (by omega))

theorem two_packing (hd : 2 ≤ D) (hc : C.card = 1) (many : 8*D^3-1 < (group F 3 C).card)
    (low : ¬ (hot F 3 2 (2*D)).Nonempty) :
    D^2 ≤ (greedy (group F 3 C) C).card := by
  apply large_packing (r := 2) (t := 2*D) (by decide) (by omega)
  · omega
  · rw [show 2 * (2 * D^2) * (2*D) = 8*D^3 by ring]
    omega
  · exact fun S hs => below low (by omega : S.card = 2)

/-! ## Accounting by width

The cap for binary signed occurrences allows one new binary petal on
each signed literal. No ternary clause can be born. We also keep a
budget for the ternary layer, to bound the size of queries via the generic
engine. The separate path calculation below drops this unused layer.
-/

def cap (D : ℕ) : Cap := fun c i =>
  if c = 2 then 2*D+1
  else if c = 3 then (if i = 1 then 8*D^3 else 2*D)
  else if i = 1 then 1 else 0

def budget (D j : ℕ) : ℕ :=
  if j = 0 then 6
  else if j = 1 then 12*(2*D+1)
  else if j = 2 then 96*D^3 + 2*D*(12*(2*D+1))
  else 12

theorem cap_one (hd : 2 ≤ D) (i : ℕ) : 1 ≤ cap D (i+1) 1 := by
  unfold cap
  have h : 0 < D^3 := by positivity
  split_ifs <;> omega

theorem budget_pos (hd : 2 ≤ D) (i : ℕ) : 0 < budget D i := by
  unfold budget
  split_ifs <;> positivity

theorem budget_bound (D j : ℕ) :
    3 * (2 * cap D (j+1) 1) + (∑ i ∈ range j, cap D (j+1) (i+1) * budget D i) ≤
      budget D j := by
  by_cases h : j < 3
  · have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      norm_num [sum_range_succ,cap,budget] <;> apply le_of_eq <;> ring
  · have hz : 0 ∈ range j := mem_range.mpr (by omega)
    have h1 : j+1 ≠ 2 := by omega
    have h2 : j+1 ≠ 3 := by omega
    have eq : budget D j = 12 := by
      simp [budget,show j ≠ 0 by omega, show j ≠ 1 by omega,show j ≠ 2 by omega]
    rw [eq]
    simp [cap,h1,h2,ite_mul,hz]
    norm_num [budget]

def Spec (D : ℕ) (F : Form) : Pick → Prop
  | none => Bounded (cap D) F
  | some (A,C,c) => SplitOK F A C c ∧ 2 ≤ A.card ∧
      (∀ b, Fits (cap D) F (child F A C b \ F)) ∧
      D * budget D (c-C.card-1) ≤ 64 * A.card

theorem selected {h : ℕ} (red : Reduced F) (clean : ∀ Q ∈ F, Clean Q)
    (hc : 0 < C.card) (hlt : C.card < j) (hj : j ≤ 3)
    (low : j = 3 → ¬ (hot F 2 1 (2*D)).Nonempty)
    (hh : 2 ≤ h) (big : h ≤ (greedy (group F j C) C).card)
    (pay : D * budget D (j-C.card-1) ≤ 64*h) :
    Spec D F (select F j h C) := by
  let A := firstClauses (greedy (group F j C) C) h
  have sub := firstClauses_sub (greedy (group F j C) C) h
  have sub' : A ⊆ group F j C := sub.trans (greedy_sub _ _)
  have ha : A.card = h := firstClauses_card _ _ big
  have pack : PetalPacking C A := fun Q hQ R hR =>
    greedy_pack (group F j C) C Q (sub hQ) R (sub hR)
  have s : SplitOK F A C j := ⟨red,clean,sub'.trans (filter_subset _ _),
    card_pos.mp (by omega),card_pos.mp hc,hlt,fun Q hQ => (mem_filter.mp (sub' hQ)).2⟩
  refine ⟨s,hh.trans ha.ge,?_,ha.symm ▸ pay⟩
  intro b i S hs hi hnew
  have hsmall := s.fresh_lt b hnew
  have hpos := card_pos.mpr hs
  have two : i = 2 := by omega
  subst i
  have old := below (low (by omega)) (show S.card = 1 by omega)
  have fresh : deg (child F A C b \ F) 2 S ≤ 1 := by
    refine (s.fresh_degree b 2 S (by decide)).trans ?_
    cases b
    · exact petal_deg_le_one pack 2 hs
    · exact le_rfl
  exact Nat.add_le_add old fresh

theorem pick_spec (hd : 2 ≤ D) (F : Form)
    (red : Reduced F) (clean : ∀ Q ∈ F, Clean Q) (hw : ∀ Q ∈ F, Q.card ≤ 3) :
    Spec D F (pick D F) := by
  unfold pick
  split
  · rename_i hb
    obtain ⟨hc,hm⟩ := first_hot hb
    apply selected red clean (by omega) (by omega) (by decide) (by simp) hd
      (one_packing (by omega) hm)
    rw [hc]
    norm_num [budget]
    omega
  rename_i hb
  split
  · rename_i hp
    obtain ⟨hc,hm⟩ := first_hot hp
    apply selected red clean (by omega) (by omega) (by decide) (fun _ => hb) hd
      (one_packing (by omega) hm)
    rw [hc]
    norm_num [budget]
    omega
  rename_i hp
  split
  · rename_i hs
    obtain ⟨hc,hm⟩ := first_hot hs
    apply selected red clean (by omega) (by omega) (by decide) (fun _ => hb)
      (by nlinarith) (two_packing hd hc hm hp)
    rw [hc]
    norm_num [budget]
    nlinarith
  rename_i hs
  change Bounded (cap D) F
  intro j S hS hj
  have hpos := card_pos.mpr hS
  by_cases h : j ≤ 3
  · rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
    · exact (below hb (by omega : S.card = 1)).trans (Nat.le_succ _)
    · by_cases h1 : S.card = 1
      · simpa [cap,h1] using (below hs h1).trans (Nat.sub_le _ _)
      · simpa [cap,h1] using below hp (show S.card = 2 by omega)
  · have he : deg F j S = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro Q hQ
      obtain ⟨hf,he,_⟩ := mem_filter.mp hQ
      exact h (he ▸ hw Q hf)
    rw [he]
    exact Nat.zero_le _

/-- The sharper rule fits the original splitting and deletion analysis. -/
def policy (D : ℕ) (hd : 2 ≤ D) : Policy 3 D 64 where
  w := cap D
  B := budget D
  one := cap_one hd
  pos := budget_pos hd
  budget := budget_bound D
  choose := by
    intro F red clean hw
    have hs := pick_spec hd F red clean hw
    cases hq : pick D F with
    | none => rw [hq] at hs; exact Or.inl hs
    | some v =>
      obtain ⟨A,C,c⟩ := v
      rw [hq] at hs
      exact Or.inr ⟨A,C,c,hs⟩

theorem validSelector (D : ℕ) (hd : 2 ≤ D) :
    ValidSelector (policy D hd) (pick D) := by
  intro F red clean hw
  have h := pick_spec hd F red clean hw
  cases hq : pick D F with
  | none => rw [hq] at h; exact h
  | some v =>
    obtain ⟨A,C,c⟩ := v
    rw [hq] at h
    exact h

theorem slots_bound (D : ℕ) (hd : 2 ≤ D) : slots (policy D hd) ≤ 512 * D^3 := by
  change (∑ i ∈ range 3, budget D i) ≤ _
  norm_num [sum_range_succ,budget]
  have h1 : D ≤ D^2 := by nlinarith
  have h2 : D^2 ≤ D^3 := by nlinarith [Nat.mul_le_mul_left D h1]
  nlinarith

/-! ## Path lengths without the ternary budget -/

variable {t r K : ℕ}

/-- Strict width decrease means every step creates a unit or a binary clause. -/
theorem short_history (hd : 2 ≤ D) (tr : Trace (policy D hd) F t r) :
    ∃ (L : Form) (T : ℕ → ℕ), L ⊆ F ∧ Bounded (cap D) L ∧ Ledger (cap D) L T ∧
      t ≤ T 0 + T 1 := by
  induction tr with
  | start F =>
    refine ⟨∅,fun _ => 0,empty_subset _,?_,fun _ => Nat.zero_le _,le_rfl⟩
    intro j S _ _
    simp [deg]
  | @step F A C c t r _ s hw he fits _ b ih =>
    obtain ⟨L,T,hs,hb,hl,ht⟩ := ih
    let G := child F A C b
    have rem : Removal F G := fun _ hQ => s.removed b hQ
    refine ⟨marks L F G,fun i => T i + (layer (G \ F) i).card,
      union_subset inter_subset_right sdiff_subset, marks_bounded hs hb (fits b),
      ledger_step hs hb rem (s.child_nonempty b he) hl, ?_⟩
    obtain ⟨P,hP⟩ := s.sel
    have hc : c ≤ 3 := (s.shape P hP).1 ▸ hw _ (s.sub hP)
    have fresh : (G \ F).Nonempty := by
      cases b
      · exact ⟨P \ C,s.petals_fresh (mem_image_of_mem _ hP)⟩
      · exact ⟨C,s.core_fresh⟩
    obtain ⟨Q,hQ⟩ := fresh
    obtain ⟨hpos,hlt⟩ := s.fresh_width b hQ
    dsimp only
    by_cases hu : Q.card = 1
    · have hu' : 0 < (layer (G \ F) 0).card := card_pos.mpr ⟨Q,mem_filter.mpr ⟨hQ,hu⟩⟩
      omega
    · have hb' : 0 < (layer (G \ F) 1).card := card_pos.mpr ⟨Q,mem_filter.mpr ⟨hQ,by omega⟩⟩
      omega

/-- At most 6K unit insertions and 12(2D+1)K binary insertions, including deletions. -/
theorem short_bound (hd : 2 ≤ D) (tr : Trace (policy D hd) F t r)
    (cov : Covered F (3*K)) : t ≤ 33 * D * K := by
  obtain ⟨L,T,hs,hb,hl,ht⟩ := short_history hd tr
  have bounds := ledger_bound (cap_one hd) hb hs cov hl (budget_bound D)
  refine ht.trans ((Nat.add_le_add (bounds 0) (bounds 1)).trans ?_)
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  norm_num [budget]
  omega

theorem short_aux (hd : 2 ≤ D) (fuel : ℕ)
    (red : Reduced F) (hc : ∀ Q ∈ F, Clean Q)
    (hw : ∀ Q ∈ F, Q.card ≤ 3) (tr : Trace (policy D hd) F t r) :
    Paths (33*D*K) (192*K/D) t r
      (solveAux exactCube (pick D) packClauses K fuel F).leaves := by
  induction fuel generalizing F t r with
  | zero => exact .leaf
  | succ f ih =>
    rw [solveAux]
    split
    · exact .leaf
    split
    · exact .leaf
    split
    · exact .leaf
    rename_i hem _ hsmall
    have he : ∀ Q ∈ F, Q.Nonempty := by
      intro Q h
      exact ne_empty_iff_nonempty.mp fun eq => hem (eq ▸ h)
    have cov := (pack_valid F).2.2 3 K hw he (lt_of_not_ge hsmall)
    have hp := validSelector D hd F red hc hw
    cases h : pick D F with
    | none => exact .leaf
    | some v =>
      obtain ⟨A,C,c⟩ := v
      rw [h] at hp
      obtain ⟨s,_,hfit,hpay⟩ := hp
      have aux (b : Bool) := ih (F := child F A C b)
        (s.child_reduced b) (s.child_clean b) (s.child_width b hw)
        (tr.step s hw he hfit hpay b)
      exact .split (short_bound hd tr cov) (tr.bounds cov hd).2 (aux true) (aux false)

/-- Joint depth and exceptional-choice bounds at every split in the executable tree. -/
theorem paths (hd : 2 ≤ D) (K : ℕ) (hw : ∀ Q ∈ F, Q.card ≤ 3) :
    Paths (33*D*K) (192*K/D) 0 0 (estimate pick D K F).leaves :=
  short_aux hd (occurrences F+1) (normalize_reduced F) (normalize_clean F)
    (fun _ hQ => hw _ (normalize_sub F hQ)) (.start _)

/-- Peak exact query size counts both variables and clauses. -/
theorem peak (hd : 2 ≤ D) (K : ℕ) {n : ℕ}
    (hw : ∀ Q ∈ F, Q.card ≤ 3) (hn : scope F ⊆ range n) :
    (estimate pick D K F).peak ≤ 2048 * D^3 * K := by
  have cert := solve_cert (K := K) (count := exactCube) hd (fun _ => rfl)
    (validSelector D hd) pack_valid hw hn
  refine cert.peak.trans (Nat.mul_le_mul_right _ ?_)
  unfold queryFactor
  exact (Nat.mul_le_mul_left (1+3) (slots_bound D hd)).trans_eq (by ring)

end MSP.Triple
