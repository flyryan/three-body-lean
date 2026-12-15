module

public import ThreeBody.SpatialAxisExchange

/-! # A rotation by a half turn and interchange preserve an isosceles flight -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Isosceles
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

namespace Exchange

lemma regular (A : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (next f t)) :
    (masses M).energyOf (next f t) (deriv (next f) t) = e ∧
    DifferentiableAt ℝ (next f) t ∧
    HasDerivAt (deriv (next f)) ((masses M).accel (next f t)) t := by
  have hj := (ordinary _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := rate hd.hasDerivAt
  refine ⟨by rw [hh.deriv,next,energy,he],hh.differentiableAt,?_⟩
  rw [show (masses M).accel (next f t) = labels (M.accel (f t)) from accel M _]
  apply (rate ha).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (rate (hu.regular hv).2.1.hasDerivAt).deriv

theorem flight (A : Flight M e D f) : Flight (masses M) e D (next f) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws _ ht
  refine ⟨by rw [next,spread];exact hx.apart,continuous.continuousAt.comp hx.cont,?_,
    regular A ht,?_,?_,?_⟩
  · simp only [next,center]
    exact hx.center
  · exact fun h => reverse (hx.last h.symm)
  · exact fun h => reverse (hx.second h.symm)
  exact fun h => reverse (hx.first h.symm)

end Exchange

def Symmetric (P : Triple3) :=
  Ejection.Frame.send Ejection.Line.flip (Exchange.labels P) = P

theorem symmetric_flight (H : MaximalFlight M Q V D f) (hm : M.m₂ = M.m₃)
    (hq : Symmetric Q) (hv : Symmetric V) (ht : t ∈ D) : Symmetric (f t) := by
  have h := Ejection.Frame.flight Ejection.Line.flip (Exchange.flight H.flight)
  rw [Exchange.same hm] at h
  have hh := Ejection.Frame.three_rate Ejection.Line.flip (Exchange.rate H.velocity)
  rw [show Ejection.Frame.send _ _ = V from hv] at hh
  exact ((H.longest _ _ _ h (by rw [Exchange.next,H.position];exact hq) hh).2 ht).symm

theorem equal_distances (h : Symmetric P) : ‖P.2.1-P.1‖ = ‖P.2.2-P.1‖ := by
  conv_lhs => rw [←h]
  simp only [Ejection.Frame.send,Exchange.labels,←map_sub,LinearIsometry.norm_map]

lemma equal_force (h : Symmetric P) (M : Masses) :
    Bounds.field M P = (-(M.G*M.m₁*(‖P.2.2-P.1‖^3)⁻¹)) • pair P := by
  rw [Bounds.field,pair,pull,pull,equal_distances h]
  module

end Tidal.Isosceles

end ThreeBody.Space
