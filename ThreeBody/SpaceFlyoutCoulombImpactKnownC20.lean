module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownFrame

/-! # Contact row 20 with reflected energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

namespace Frame

set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def eq20 (d₀ : Frame) :=
  -3768917312160*d₀.sqU^3*d₀.m^4-31497380394480*d₀.sqU^3*d₀.m^3*d₀.K+3768917312160*d₀.sqU^3*d₀.m^2*d₀.K
    +47246070591720*d₀.sqU^3*d₀.m*d₀.K^2+3768917312160*d₀.sqU^3*d₀.K^2
    -56533759682400*d₀.sqU^2*d₀.sqV*d₀.m^4-157486901972400*d₀.sqU^2*d₀.sqV*d₀.m^3*d₀.K
    -6821985069900*d₀.sqU^2*d₀.sqV*d₀.m^3+56533759682400*d₀.sqU^2*d₀.sqV*d₀.m^2*d₀.K
    +11897169375*d₀.sqU^2*d₀.sqV*d₀.m^2+236230352958600*d₀.sqU^2*d₀.sqV*d₀.m*d₀.K^2
    +13643970139800*d₀.sqU^2*d₀.sqV*d₀.m*d₀.K-250990250*d₀.sqU^2*d₀.sqV*d₀.m
    +56533759682400*d₀.sqU^2*d₀.sqV*d₀.K^2+55971323100*d₀.sqU^2*d₀.sqV*d₀.K+5139432698400*d₀.sqU^2*d₀.m^4
    +36343131224400*d₀.sqU^2*d₀.m^3*d₀.K-1691292903300*d₀.sqU^2*d₀.m^2*d₀.K*d₀.G
    -5139432698400*d₀.sqU^2*d₀.m^2*d₀.K-54514696836600*d₀.sqU^2*d₀.m*d₀.K^2
    +1691292903300*d₀.sqU^2*d₀.K^2*d₀.G-5139432698400*d₀.sqU^2*d₀.K^2
    -56533759682400*d₀.sqU*d₀.sqV^2*d₀.m^4-94492141183440*d₀.sqU*d₀.sqV^2*d₀.m^3*d₀.K
    -13643970139800*d₀.sqU*d₀.sqV^2*d₀.m^3+56533759682400*d₀.sqU*d₀.sqV^2*d₀.m^2*d₀.K
    +39657231250*d₀.sqU*d₀.sqV^2*d₀.m^2+141738211775160*d₀.sqU*d₀.sqV^2*d₀.m*d₀.K^2
    +27287940279600*d₀.sqU*d₀.sqV^2*d₀.m*d₀.K-15542712500*d₀.sqU*d₀.sqV^2*d₀.m
    +56533759682400*d₀.sqU*d₀.sqV^2*d₀.K^2+243845217000*d₀.sqU*d₀.sqV^2*d₀.K+12487756670*d₀.sqU*d₀.sqV^2
    +30836596190400*d₀.sqU*d₀.sqV*d₀.m^4+72686262448800*d₀.sqU*d₀.sqV*d₀.m^3*d₀.K
    -3504953251800*d₀.sqU*d₀.sqV*d₀.m^3*d₀.G+4547990046600*d₀.sqU*d₀.sqV*d₀.m^3
    -10147757419800*d₀.sqU*d₀.sqV*d₀.m^2*d₀.K*d₀.G-30836596190400*d₀.sqU*d₀.sqV*d₀.m^2*d₀.K
    -18361062720*d₀.sqU*d₀.sqV*d₀.m^2*d₀.G+1677698750*d₀.sqU*d₀.sqV*d₀.m^2
    -109029393673200*d₀.sqU*d₀.sqV*d₀.m*d₀.K^2+3504953251800*d₀.sqU*d₀.sqV*d₀.m*d₀.K*d₀.G
    -9095980093200*d₀.sqU*d₀.sqV*d₀.m*d₀.K+17251234000*d₀.sqU*d₀.sqV*d₀.m*d₀.G
    -1168317750600*d₀.sqU*d₀.sqV*d₀.m*d₀.L-751061411100*d₀.sqU*d₀.sqV*d₀.m*d₀.p^2*d₀.tau
    -2002830429600*d₀.sqU*d₀.sqV*d₀.m*d₀.p*d₀.q*d₀.tau+1001415214800*d₀.sqU*d₀.sqV*d₀.m*d₀.q^2*d₀.tau
    +5632917500*d₀.sqU*d₀.sqV*d₀.m+10147757419800*d₀.sqU*d₀.sqV*d₀.K^2*d₀.G
    -30836596190400*d₀.sqU*d₀.sqV*d₀.K^2+115845950220*d₀.sqU*d₀.sqV*d₀.K*d₀.G
    -6765171613200*d₀.sqU*d₀.sqV*d₀.K*d₀.L-4510114408800*d₀.sqU*d₀.sqV*d₀.K*d₀.p^2*d₀.tau
    -4510114408800*d₀.sqU*d₀.sqV*d₀.K*d₀.p*d₀.q*d₀.tau-16397997000*d₀.sqU*d₀.sqV*d₀.K
    -1713144232800*d₀.sqU*d₀.m^4-9911763061200*d₀.sqU*d₀.m^3*d₀.K+1127528602200*d₀.sqU*d₀.m^2*d₀.K*d₀.G
    +1713144232800*d₀.sqU*d₀.m^2*d₀.K+14867644591800*d₀.sqU*d₀.m*d₀.K^2-1127528602200*d₀.sqU*d₀.K^2*d₀.G
    +1713144232800*d₀.sqU*d₀.K^2-3768917312160*d₀.sqV^3*d₀.m^4-4499625770640*d₀.sqV^3*d₀.m^3*d₀.K
    -1364397013980*d₀.sqV^3*d₀.m^3+3768917312160*d₀.sqV^3*d₀.m^2*d₀.K+11897169375*d₀.sqV^3*d₀.m^2
    +6749438655960*d₀.sqV^3*d₀.m*d₀.K^2+2728794027960*d₀.sqV^3*d₀.m*d₀.K-5599221250*d₀.sqV^3*d₀.m
    +3768917312160*d₀.sqV^3*d₀.K^2+55971323100*d₀.sqV^3*d₀.K+12487756670*d₀.sqV^3
    +5139432698400*d₀.sqV^2*d₀.m^4+7268626244880*d₀.sqV^2*d₀.m^3*d₀.K-1168317750600*d₀.sqV^2*d₀.m^3*d₀.G
    +1515996682200*d₀.sqV^2*d₀.m^3-1691292903300*d₀.sqV^2*d₀.m^2*d₀.K*d₀.G
    -5139432698400*d₀.sqV^2*d₀.m^2*d₀.K-18361062720*d₀.sqV^2*d₀.m^2*d₀.G+1677698750*d₀.sqV^2*d₀.m^2
    -10902939367320*d₀.sqV^2*d₀.m*d₀.K^2+1168317750600*d₀.sqV^2*d₀.m*d₀.K*d₀.G
    -3031993364400*d₀.sqV^2*d₀.m*d₀.K+51753702000*d₀.sqV^2*d₀.m*d₀.G-3504953251800*d₀.sqV^2*d₀.m*d₀.L
    -2253184233300*d₀.sqV^2*d₀.m*d₀.p^2*d₀.tau+2002830429600*d₀.sqV^2*d₀.m*d₀.p*d₀.q*d₀.tau
    -1001415214800*d₀.sqV^2*d₀.m*d₀.q^2*d₀.tau+19505314500*d₀.sqV^2*d₀.m
    +1691292903300*d₀.sqV^2*d₀.K^2*d₀.G-5139432698400*d₀.sqV^2*d₀.K^2+115845950220*d₀.sqV^2*d₀.K*d₀.G
    -6765171613200*d₀.sqV^2*d₀.K*d₀.L-4510114408800*d₀.sqV^2*d₀.K*d₀.p^2*d₀.tau
    +4510114408800*d₀.sqV^2*d₀.K*d₀.p*d₀.q*d₀.tau-16397997000*d₀.sqV^2*d₀.K+223993770*d₀.sqV^2*d₀.G
    -13354581240*d₀.sqV^2*d₀.L-6677290620*d₀.sqV^2*d₀.p^2*d₀.tau-5341832496*d₀.sqV^2*d₀.q^2*d₀.tau
    -4260357040*d₀.sqV^2-1713144232800*d₀.sqV*d₀.m^4-3303921020400*d₀.sqV*d₀.m^3*d₀.K
    +500707607400*d₀.sqV*d₀.m^3*d₀.G-324856431900*d₀.sqV*d₀.m^3+1127528602200*d₀.sqV*d₀.m^2*d₀.K*d₀.G
    +1713144232800*d₀.sqV*d₀.m^2*d₀.K+3672212544*d₀.sqV*d₀.m^2*d₀.G-811426525*d₀.sqV*d₀.m^2
    +4955881530600*d₀.sqV*d₀.m*d₀.K^2-500707607400*d₀.sqV*d₀.m*d₀.K*d₀.G+649712863800*d₀.sqV*d₀.m*d₀.K
    -10350740400*d₀.sqV*d₀.m*d₀.G+500707607400*d₀.sqV*d₀.m*d₀.L-1001415214800*d₀.sqV*d₀.m*d₀.p^2*d₀.tau
    +1001415214800*d₀.sqV*d₀.m*d₀.p*d₀.q*d₀.tau-50198050*d₀.sqV*d₀.m-1127528602200*d₀.sqV*d₀.K^2*d₀.G
    +1713144232800*d₀.sqV*d₀.K^2-45451450044*d₀.sqV*d₀.K*d₀.G+2255057204400*d₀.sqV*d₀.K*d₀.L
    -1771830660600*d₀.sqV*d₀.K*d₀.p^2*d₀.tau+644302058400*d₀.sqV*d₀.K*d₀.q^2*d₀.tau+2585097900*d₀.sqV*d₀.K
    +81578296800*d₀.m^4+367102335600*d₀.m^3*d₀.K-80537757300*d₀.m^2*d₀.K*d₀.G-81578296800*d₀.m^2*d₀.K
    -550653503400*d₀.m*d₀.K^2+80537757300*d₀.K^2*d₀.G-81578296800*d₀.K^2

variable {d₀ : Frame} (j : d₀.Valid)
include j

set_option maxHeartbeats 9000000 in
lemma diff20 :
    (836501265600*d₀.u*d₀.v^4)*
      ((d₀.atSign 1).c20-(d₀.atSign (-1)).c20)=
    d₀.u*d₀.cusp*d₀.singleMass*d₀.A^5*d₀.eq20 := by
  have hu := j.une
  have hv := j.vne
  have ha := j.plus.ne'
  simp only [atSign,Data.c20,eq20,sqU,sqV,cusp,skew,mixing,
    tau,whole,singleMass]
  field_simp
  ring

theorem vanishes20 (he : (d₀.atSign 1).c20=(d₀.atSign (-1)).c20) :
    d₀.eq20=0 := by
  have he' := diff20 j
  rw [he,sub_self,mul_zero] at he'
  apply (mul_eq_zero.mp he'.symm).resolve_left
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero j.une j.cusp_pos.ne') j.single.ne') (pow_ne_zero _ j.plus.ne')

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
