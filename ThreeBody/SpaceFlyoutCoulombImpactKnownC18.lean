module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownFrame

/-! # Contact row 18 with reflected energy -/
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

def eq18 (d₀ : Frame) :=
  -251727315840*d₀.sqU^3*d₀.m^4-60071291280*d₀.sqU^3*d₀.m^3+251727315840*d₀.sqU^3*d₀.m^2*d₀.K
    +120142582560*d₀.sqU^3*d₀.m*d₀.K+251727315840*d₀.sqU^3*d₀.K^2-839091052800*d₀.sqU^2*d₀.sqV*d₀.m^4
    -600712912800*d₀.sqU^2*d₀.sqV*d₀.m^3+839091052800*d₀.sqU^2*d₀.sqV*d₀.m^2*d₀.K
    +1201425825600*d₀.sqU^2*d₀.sqV*d₀.m*d₀.K+384142500*d₀.sqU^2*d₀.sqV*d₀.m
    +839091052800*d₀.sqU^2*d₀.sqV*d₀.K^2+57105972000*d₀.sqU^2*d₀.sqV*d₀.K-18690750*d₀.sqU^2*d₀.sqV
    +228843014400*d₀.sqU^2*d₀.m^4-26221595400*d₀.sqU^2*d₀.m^3*d₀.G+66745879200*d₀.sqU^2*d₀.m^3
    -228843014400*d₀.sqU^2*d₀.m^2*d₀.K+26221595400*d₀.sqU^2*d₀.m*d₀.K*d₀.G-133491758400*d₀.sqU^2*d₀.m*d₀.K
    -228843014400*d₀.sqU^2*d₀.K^2-251727315840*d₀.sqU*d₀.sqV^2*d₀.m^4-300356456400*d₀.sqU*d₀.sqV^2*d₀.m^3
    +251727315840*d₀.sqU*d₀.sqV^2*d₀.m^2*d₀.K+600712912800*d₀.sqU*d₀.sqV^2*d₀.m*d₀.K
    +605745000*d₀.sqU*d₀.sqV^2*d₀.m+251727315840*d₀.sqU*d₀.sqV^2*d₀.K^2+57105972000*d₀.sqU*d₀.sqV^2*d₀.K
    -4711104180*d₀.sqU*d₀.sqV^2+228843014400*d₀.sqU*d₀.sqV*d₀.m^4-78664786200*d₀.sqU*d₀.sqV*d₀.m^3*d₀.G
    +200237637600*d₀.sqU*d₀.sqV*d₀.m^3-228843014400*d₀.sqU*d₀.sqV*d₀.m^2*d₀.K
    -23565381840*d₀.sqU*d₀.sqV*d₀.m^2*d₀.G+78664786200*d₀.sqU*d₀.sqV*d₀.m*d₀.K*d₀.G
    -400475275200*d₀.sqU*d₀.sqV*d₀.m*d₀.K+1219218000*d₀.sqU*d₀.sqV*d₀.m*d₀.G
    -78664786200*d₀.sqU*d₀.sqV*d₀.m*d₀.L-50570219700*d₀.sqU*d₀.sqV*d₀.m*d₀.p^2*d₀.tau
    -44951306400*d₀.sqU*d₀.sqV*d₀.m*d₀.p*d₀.q*d₀.tau-22475653200*d₀.sqU*d₀.sqV*d₀.m*d₀.q^2*d₀.tau
    +213003000*d₀.sqU*d₀.sqV*d₀.m-228843014400*d₀.sqU*d₀.sqV*d₀.K^2+23565381840*d₀.sqU*d₀.sqV*d₀.K*d₀.G
    -24473988000*d₀.sqU*d₀.sqV*d₀.K+190450260*d₀.sqU*d₀.sqV*d₀.G-11782690920*d₀.sqU*d₀.sqV*d₀.L
    -5891345460*d₀.sqU*d₀.sqV*d₀.p^2*d₀.tau-23565381840*d₀.sqU*d₀.sqV*d₀.p*d₀.q*d₀.tau
    +4713076368*d₀.sqU*d₀.sqV*d₀.q^2*d₀.tau+52228800*d₀.sqU*d₀.sqV-38140502400*d₀.sqU*d₀.m^4
    +11237826600*d₀.sqU*d₀.m^3*d₀.G-14302688400*d₀.sqU*d₀.m^3+38140502400*d₀.sqU*d₀.m^2*d₀.K
    -11237826600*d₀.sqU*d₀.m*d₀.K*d₀.G+28605376800*d₀.sqU*d₀.m*d₀.K+38140502400*d₀.sqU*d₀.K^2
    +109336500*d₀.sqV^3*d₀.m-18690750*d₀.sqV^3+406406000*d₀.sqV^2*d₀.m*d₀.G-26221595400*d₀.sqV^2*d₀.m*d₀.L
    -16856739900*d₀.sqV^2*d₀.m*d₀.p^2*d₀.tau+44951306400*d₀.sqV^2*d₀.m*d₀.p*d₀.q*d₀.tau
    +22475653200*d₀.sqV^2*d₀.m*d₀.q^2*d₀.tau+38493000*d₀.sqV^2*d₀.m+190450260*d₀.sqV^2*d₀.G
    -11782690920*d₀.sqV^2*d₀.L-5891345460*d₀.sqV^2*d₀.p^2*d₀.tau+23565381840*d₀.sqV^2*d₀.p*d₀.q*d₀.tau
    +4713076368*d₀.sqV^2*d₀.q^2*d₀.tau+52228800*d₀.sqV^2-243843600*d₀.sqV*d₀.m*d₀.G
    +11237826600*d₀.sqV*d₀.m*d₀.L-22475653200*d₀.sqV*d₀.m*d₀.p^2*d₀.tau
    -22475653200*d₀.sqV*d₀.m*d₀.p*d₀.q*d₀.tau+21867300*d₀.sqV*d₀.m+50625575*d₀.sqV*d₀.G^2
    -2315673360*d₀.sqV*d₀.G*d₀.L+11578366800*d₀.sqV*d₀.G*d₀.p^2*d₀.tau-63483420*d₀.sqV*d₀.G
    +2356538184*d₀.sqV*d₀.L-11782690920*d₀.sqV*d₀.p^2*d₀.tau+11179350*d₀.sqV

variable {d₀ : Frame} (j : d₀.Valid)
include j

set_option maxHeartbeats 9000000 in
lemma diff18 :
    (23156733600*d₀.u*d₀.v^3)*
      ((d₀.atSign 1).c18-(d₀.atSign (-1)).c18)=
    d₀.cusp*d₀.singleMass*d₀.A^4*d₀.eq18 := by
  have hu := j.une
  have hv := j.vne
  have ha := j.plus.ne'
  simp only [atSign,Data.c18,eq18,sqU,sqV,cusp,skew,mixing,
    tau,whole,singleMass]
  field_simp
  ring

theorem vanishes18 (he : (d₀.atSign 1).c18=(d₀.atSign (-1)).c18) :
    d₀.eq18=0 := by
  have he' := diff18 j
  rw [he,sub_self,mul_zero] at he'
  apply (mul_eq_zero.mp he'.symm).resolve_left
  exact mul_ne_zero (mul_ne_zero j.cusp_pos.ne' j.single.ne') (pow_ne_zero _ j.plus.ne')

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
