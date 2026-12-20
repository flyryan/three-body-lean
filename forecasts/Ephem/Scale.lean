module

public import Ephem.Profile

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
def factor (M:Masses) (P Z:Triple3) :=
  ‖Tidal.spin P Z‖*‖Flyout.offset M Z‖/gm M

theorem Profile.small (p:Profile M f T a b c) (h:8*b*c<gm M):
    ∀ᶠ t in atTop, factor M (f t) (deriv f t)<1/8:=by
  obtain ⟨W,hw,hW⟩:=p.leaving
  have hb:0≤b:=(norm_nonneg _).trans (p.turn T le_rfl)
  have k:=lt_of_le_of_lt (mul_le_mul_of_nonneg_left hW (show 0≤8*b by positivity)) h
  filter_upwards [eventually_ge_atTop T,((hw.norm.const_mul (8*b)).eventually (gt_mem_nhds k))] with t ht p₁
  have he:=mul_le_mul_of_nonneg_right (p.turn t ht) (norm_nonneg (Flyout.offset M (deriv f t)))
  rw [factor,div_lt_iff₀ (gm_pos M)]
  linarith only [he,p₁]

lemma unit_invariant (hk:0<k) (hu:0<u) (hv:0<v) :
    (u*v*a)*(v*b)/(u*v^2*k) = a*b/k :=by
  field_simp

/-- The three numerical requirements alone force a lower bound on a
dimensionless quantity at every future snapshot after a successful check. -/
theorem large {B:Bounds M} (g:B.Future f D T) (hk:gm M≤2) (hr:1/64≤B.minimum)
    (hv:1≤B.v) (ht:T≤t): 1/8 ≤ factor M (f t) (deriv f t):=by
  have k:=gm_pos M
  have w:B.minimum=B.j^2/(2*gm M):=by rw [Bounds.minimum,Flyout.floorRadius,gm,mul_assoc]
  rw [w,le_div_iff₀ (by positivity)] at hr
  have hj:=B.angular
  have p:gm M ≤ 8*B.j:=by
    have :=mul_le_mul_of_nonneg_right hk k.le
    nlinarith only [hr,this,k,hj]
  have u:=le_trans (le_add_of_nonneg_right (B.cost_nonneg B.torque_pos.le (f t))) (g.angular t ht)
  have hs:0<Flyout.speed M (f t) (deriv f t):=B.pace.trans (g.speed_bound t ht)
  have hp:0<‖Flyout.offset M (f t)‖:=by
    by_contra! h
    rw [Flyout.speed,Early.outward,le_antisymm h (norm_nonneg _),div_zero] at hs
    exact lt_irrefl _ hs
  have z:=hv.trans <| ((g.speed_bound t ht).le.trans (le_abs_self _)).trans
    (Early.projection _ _ hp)
  have m:=mul_le_mul u z zero_le_one (norm_nonneg _)
  rw [factor,le_div_iff₀ k]
  linarith only [p,m]

/-- Even matching just this one dimensionless diagnostic on a cofinal
sequence would contradict eligibility. Time origins and units are free. -/
theorem no_launch {N:Masses} {g:ℝ→Triple3} {B:Bounds N} {I:Set ℝ}
    {P₀ V₀:Triple3} (h:MaximalFlight N P₀ V₀ I g) (ht:t∈I)
    (hk:gm N≤2) (hr:1/64≤B.minimum) (hv:1≤B.v)
    (p:∀ᶠ s in atTop,factor M (f s) (deriv f s)<1/8)
    (he:∀ R:ℝ,∃ s≥R,∃ u≥t,factor M (f s) (deriv f s)=factor N (g u) (deriv g u)) :
    ¬B.Check (g t) (deriv g t):=by
  intro c
  obtain ⟨R,hR⟩:=eventually_atTop.1 p
  obtain ⟨s,hs,u,hu,hu'⟩:=he R
  exact not_lt_of_ge (large (c.future ht h) hk hr hv hu) (hu' ▸ hR s hs)

end Ephem
