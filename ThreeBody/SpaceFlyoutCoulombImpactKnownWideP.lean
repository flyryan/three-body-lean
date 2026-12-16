module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownWide

/-! # Positive tensor Bernstein coefficients for negative speed -/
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

namespace Wide

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def slice0 (T D : ℝ) : ℝ :=
  10021725000000*(2-T)^6*(1-D)^3
    +46784587500000*(2-T)^6*D*(1-D)^2
    +63504000000000*(2-T)^6*D^2*(1-D)
    +26741137500000*(2-T)^6*D^3
    +209503665000000*T*(2-T)^5*(1-D)^3
    +620500230000000*T*(2-T)^5*D*(1-D)^2
    +721703115000000*T*(2-T)^5*D^2*(1-D)
    +310706550000000*T*(2-T)^5*D^3
    +897192450000000*T^2*(2-T)^4*(1-D)^3
    +2721088188000000*T^2*(2-T)^4*D*(1-D)^2
    +3199385763000000*T^2*(2-T)^4*D^2*(1-D)
    +1431519075000000*T^2*(2-T)^4*D^3
    +1694167650000000*T^3*(2-T)^3*(1-D)^3
    +5577257139750000*T^3*(2-T)^3*D*(1-D)^2
    +6952213813500000*T^3*(2-T)^3*D^2*(1-D)
    +3268513653750000*T^3*(2-T)^3*D^3
    +1644059025000000*T^4*(2-T)^2*(1-D)^3
    +5908475778750000*T^4*(2-T)^2*D*(1-D)^2
    +7837968783780000*T^4*(2-T)^2*D^2*(1-D)
    +3878129262150000*T^4*(2-T)^2*D^3
    +806996925000000*T^5*(2-T)*(1-D)^3
    +3147739265250000*T^5*(2-T)*D*(1-D)^2
    +4403642236524000*T^5*(2-T)*D^2*(1-D)
    +2250896204250000*T^5*(2-T)*D^3
    +159395040000000*T^6*(1-D)^3
    +669148080750000*T^6*D*(1-D)^2
    +976700618244000*T^6*D^2*(1-D)
    +502304509350000*T^6*D^3

lemma slice0_pos {T D : ℝ} (ht : 0<T) (ht' : T<2) (hd : 0<D) (hd' : D<1) :
    0<slice0 T D := by
  have h₁ := sub_pos.mpr ht'
  have h₂ := sub_pos.mpr hd'
  unfold slice0
  positivity

def slice1 (T D : ℝ) : ℝ :=
  13258609875000*(2-T)^6*(1-D)^3
    +74071875937500*(2-T)^6*D*(1-D)^2
    +108367922250000*(2-T)^6*D^2*(1-D)
    +47554656187500*(2-T)^6*D^3
    +358242436125000*T*(2-T)^5*(1-D)^3
    +1065872524500000*T*(2-T)^5*D*(1-D)^2
    +1270509809625000*T*(2-T)^5*D^2*(1-D)
    +562879721250000*T*(2-T)^5*D^3
    +1592333032500000*T^2*(2-T)^4*(1-D)^3
    +4814224872187500*T^2*(2-T)^4*D*(1-D)^2
    +5738976861975000*T^2*(2-T)^4*D^2*(1-D)
    +2624185731037500*T^2*(2-T)^4*D^3
    +3052079966250000*T^3*(2-T)^3*(1-D)^3
    +10011204136696500*T^3*(2-T)^3*D*(1-D)^2
    +12601695926709000*T^3*(2-T)^3*D^2*(1-D)
    +6028753295362500*T^3*(2-T)^3*D^3
    +2985786916875000*T^4*(2-T)^2*(1-D)^3
    +10695910282902000*T^4*(2-T)^2*D*(1-D)^2
    +14287171972887000*T^4*(2-T)^2*D^2*(1-D)
    +7170670520724000*T^4*(2-T)^2*D^3
    +1473005543625000*T^5*(2-T)*(1-D)^3
    +5730176277589500*T^5*(2-T)*D*(1-D)^2
    +8051167473698880*T^5*(2-T)*D^2*(1-D)
    +4160041109785500*T^5*(2-T)*D^3
    +291949386750000*T^6*(1-D)^3
    +1223045907759000*T^6*D*(1-D)^2
    +1788856452920880*T^6*D^2*(1-D)
    +926081077269000*T^6*D^3

lemma slice1_pos {T D : ℝ} (ht : 0<T) (ht' : T<2) (hd : 0<D) (hd' : D<1) :
    0<slice1 T D := by
  have h₁ := sub_pos.mpr ht'
  have h₂ := sub_pos.mpr hd'
  unfold slice1
  positivity

def slice2 (T D : ℝ) : ℝ :=
  3629979596250*(2-T)^6*(1-D)^3
    +28270025240625*(2-T)^6*D*(1-D)^2
    +45650111692500*(2-T)^6*D^2*(1-D)
    +21010066048125*(2-T)^6*D^3
    +151565309358750*T*(2-T)^5*(1-D)^3
    +453258267525000*T*(2-T)^5*D*(1-D)^2
    +555700571448750*T*(2-T)^5*D^2*(1-D)
    +254007613282500*T*(2-T)^5*D^3
    +703376852850000*T^2*(2-T)^4*(1-D)^3
    +2118631323886875*T^2*(2-T)^4*D*(1-D)^2
    +2564031637046250*T^2*(2-T)^4*D^2*(1-D)
    +1199624686509375*T^2*(2-T)^4*D^3
    +1370453909737500*T^3*(2-T)^3*(1-D)^3
    +4476495936001500*T^3*(2-T)^3*D*(1-D)^2
    +5694081300219000*T^3*(2-T)^3*D^2*(1-D)
    +2773920363825000*T^3*(2-T)^3*D^3
    +1352304011756250*T^4*(2-T)^2*(1-D)^3
    +4826232161323875*T^4*(2-T)^2*D*(1-D)^2
    +6493292306326980*T^4*(2-T)^2*D^2*(1-D)
    +3307165266491015*T^4*(2-T)^2*D^3
    +670707036483750*T^5*(2-T)*(1-D)^3
    +2600830624009500*T^5*(2-T)*D*(1-D)^2
    +3669932460931686*T^5*(2-T)*D^2*(1-D)
    +1917156193579480*T^5*(2-T)*D^3
    +133415411377500*T^6*(1-D)^3
    +557451317084625*T^6*D*(1-D)^2
    +816740277533706*T^6*D^2*(1-D)
    +425527673351465*T^6*D^3

lemma slice2_pos {T D : ℝ} (ht : 0<T) (ht' : T<2) (hd : 0<D) (hd' : D<1) :
    0<slice2 T D := by
  have h₁ := sub_pos.mpr ht'
  have h₂ := sub_pos.mpr hd'
  unfold slice2
  positivity

/-- Clear the denominator of the fourteenth row after solving it for b.
Express the negative speed numerator in a tensor Bernstein basis.
The terms are strictly positive in the open box. -/
def certificate (a T D : ℝ) :=
  (1-100*a)^2*slice0 T D +
    (100*a)*(1-100*a)*slice1 T D + (100*a)^2*slice2 T D

theorem certificate_pos {a T D : ℝ} (ha : 0<a) (ha' : a<1/100)
    (ht : 0<T) (ht' : T<2) (hd : 0<D) (hd' : D<1) : 0<certificate a T D := by
  have h₀ : 0<1-100*a := by linarith only [ha']
  have h₁ := slice0_pos ht ht' hd hd'
  have h₂ := slice1_pos ht ht' hd hd'
  have h₃ := slice2_pos ht ht' hd hd'
  unfold certificate
  positivity

end Wide

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
