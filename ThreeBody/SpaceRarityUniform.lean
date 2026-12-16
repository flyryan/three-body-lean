module

public import ThreeBody.SpaceRarityBest

/-! # The threshold that works simultaneously for every mass split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning
namespace Arc
variable {k : ℝ}

lemma Best.high (h : Best k) : 11<k := by
  by_contra! hu
  obtain ⟨t,hj⟩ := (peak h.curve).mem
  have j := strip_of_room h.curve (summit_pos h.curve) hj
  have g := point h.curve (summit_pos h.curve) hj
  have hp := pressure_bound (zero_lt_one.trans h.curve) hj
  have ht : t≤1/140 := by linarith only [hp,h.reserve]
  have hd : k*t≤11/140 := (mul_le_mul hu ht j.pos.le (by norm_num)).trans (by norm_num)
  have hn : 1/2<Locator.quotient k (summit k) t := by
    rw [g.equation,share,lt_div_iff₀ j.denom]
    unfold den
    have hd₀ := j.pos.le.trans j.ahead
    linarith only [mul_nonneg hd₀ g.mean.le,mul_nonneg hd₀ j.pos.le,hd,g.wide,ht]
  have hw : 278784*Locator.meanSq k (summit k) t*t*(4*(k*t)-3*t)^3 ≤
      278784*(1/32)*(1/140)*(11/35:ℝ)^3 := by
    have := g.mean
    have := j.pos
    have hl : 0<4*(k*t)-3*t := j.span_pos
    gcongr
    · exact g.wide.le
    linarith only [hd,j.pos]
  have hh := mul_le_mul hn.le h.reserve (by norm_num) g.spread.le
  have he := hj.equation
  unfold Locator.scaleError at he
  linarith only [hw,he,pow_le_pow_left₀ (by norm_num) hh 2]

lemma Best.no_exceptions (h : Best k) : ListAt k ∅ ∅ := by
  obtain ⟨b,g⟩ := fold_exists
  have hb : b≤21/2 := g.inside.2
  exact none_after g (by linarith only [h.high,hb])

lemma Best.below (h : Best k) {M : Masses} (hu : ratio (heaviest M)<onset k) : price M 16 := by
  rw [order_sixteen]
  by_cases hx : (heaviest M).m₂=(heaviest M).m₃
  · exact .inl hx
  exact .inr (hu.trans_le (h.le (unequal (heaviest M).h₂ (heaviest M).h₃ hx)))

/-- The same pair of lighter masses witnesses sharpness simultaneously
for all gravities and every greater ratio, including the boundary. -/
theorem Best.witness (h : Best k) :
    ∃ b c : ℝ, 0<b ∧ 0<c ∧ parameter b c=k ∧
      ∀ q G : ℝ, onset k≤q → 0<G →
        ∃ M : Masses, M.G=G ∧ M.m₁=q*(b+c) ∧ M.m₂=b ∧ M.m₃=c ∧
          heaviest M=M ∧ ratio (heaviest M)=q ∧ price M 18 := by
  obtain ⟨b,c,hb,hc,hs⟩ := split h.curve
  refine ⟨b,c,hb,hc,hs,?_⟩
  intro q G hq hg
  have hl := h.bounds.1
  obtain ⟨M,hm,hm₂,hm₃,hmG,hh,hk,hr⟩ := set_ratio (q:=q) hb hc hg
    (by linarith only [hl,hq]) hs
  have hv := h.no_exceptions.diagram (M:=M) (by rwa [hh]) h.curve
  refine ⟨M,hmG,hm,hm₂,hm₃,hh,by rwa [hh],hv.2.1.mpr ?_⟩
  rw [hh,hr]
  exact ⟨hq,by simp⟩

end Arc

/-- A sharp uniform bound on the relative mass of the heaviest body. -/
def universal (d : ℝ) : Prop :=
  ∀ q G : ℝ, 0<G →
    ((∀ M : Masses, M.G=G → ratio (heaviest M)=q → price M 16) ↔ q<d)

theorem Arc.Best.uniform {k : ℝ} (h : Arc.Best k) : universal (onset k) := by
  intro q G hg
  constructor
  · intro hu
    by_contra! hq
    obtain ⟨_,_,_,_,_,hw⟩ := h.witness
    obtain ⟨M,hm,_,_,_,_,hr,he⟩ := hw q G hq hg
    have := unique_order (hu M hm hr) he
    omega
  intro hq M _ hr
  exact h.below (hr.trans_lt hq)

theorem universal_iff {d : ℝ} {k : ℝ} (h : Arc.Best k) : universal d ↔ d=onset k := by
  refine ⟨fun g => ?_,fun e => e.symm ▸ h.uniform⟩
  have he (q : ℝ) := (g q 1 zero_lt_one).symm.trans (h.uniform q 1 zero_lt_one)
  exact le_antisymm (le_of_not_gt (fun h => (lt_irrefl _) ((he _).mp h)))
    (le_of_not_gt (fun h => (lt_irrefl _) ((he _).mpr h)))

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
