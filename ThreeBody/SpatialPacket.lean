module

public import ThreeBody.SpatialForecast
public import ThreeBody.SpaceSearchBounded

/-! # Rational certificates for positions along the unique physical flight -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

variable {X : Triple3} {i : Choices} {ε : ℝ} {l r : ℚ} {N : ℕ}

open Search

variable {a : ℕ → Sphere} {o : Oracle} {m : Weights} {tol : ℚ}
  {P : Packet} {R : Positions} {level : ℕ}

namespace Formula

variable (F : Formula M X V a f)
include F

theorem packet (ok : P.verify tol = some R) (hp : P.AccurateFor M a T) :
    T ∈ events a ∧ ‖f T - restoreAt M X V T (realize R)‖ < (tol:ℝ) := by
  obtain ⟨⟨u,⟨hu,hT⟩,_⟩,hs⟩ := Packet.verified ok hp F.disk
  refine ⟨⟨u,abs_lt.mp hu,hT⟩,?_⟩
  have h := F.position u hu
  rw [readPosition,hT] at h
  rw [←h,restore_sub]
  exact (hs _ hu hT).2.2

theorem stops (ha : Accurate o a T) (ht : 0 < tol) :
    Hit o tol ↔ T ∈ events a := by
  rw [hit_iff ha F.disk ht]
  exact ⟨fun ⟨u,hu,h⟩ => ⟨u,abs_lt.mp hu,h⟩,fun ⟨u,hu,h⟩ => ⟨u,abs_lt.mpr hu,h⟩⟩

theorem returned (ha : Accurate o a T) (hm : Reliable m M)
    (hp : forecastUpTo o m tol level = some P) :
    P.AccurateFor M a T ∧ P.verify tol = some P.output ∧
    T ∈ events a ∧ ‖f T - restoreAt M X V T (realize P.output)‖ < (tol:ℝ) := by
  obtain ⟨h,_,rfl⟩ := forecastUpTo_iff.mp hp
  obtain ⟨hh,ok,_⟩ := fast_spec hm ha F.disk h
  exact ⟨hh,ok,F.packet ok hh⟩

theorem finite_iff (ha : Accurate o a T) (ht : 0 < tol) (m : Weights) :
    T ∈ events a ↔ ∃ P, ∀ᶠ d in atTop, forecastUpTo o m tol d = some P := by
  rw [←F.stops ha ht]
  constructor
  · intro h
    exact ⟨fast o m tol h,(eventually_ge_atTop _).mono (fun _ hd => forecastUpTo_eq h hd)⟩
  rintro ⟨P,hP⟩
  obtain ⟨d,hd⟩ := hP.exists
  exact (forecastUpTo_iff.mp hd).choose

end Formula

namespace MaximalFlight

variable (H : MaximalFlight M X V D f)
include H

theorem search_iff (hi : Covers i X) (ha : Accurate o (expansion M X V i) T)
    (ht : 0 < tol) : Hit o tol ↔ T ∈ D := by
  obtain ⟨g,F⟩ := hi.formula M V
  rw [(H.unique F.maximal).1]
  exact F.stops ha ht

theorem answer (hi : Covers i X) (ha : Accurate o (expansion M X V i) T)
    (hm : Reliable m M) (h : Hit o tol) :
    let P := fast o m tol h
    P.AccurateFor M (expansion M X V i) T ∧ P.verify tol = some P.output ∧
    T ∈ D ∧ ‖f T - restoreAt M X V T (realize P.output)‖ < (tol:ℝ) := by
  obtain ⟨g,F⟩ := hi.formula M V
  obtain ⟨hh,ok,ht,he⟩ := F.returned ha hm (forecastUpTo_eq h le_rfl)
  have H' := H.unique F.maximal
  have hT := H'.1.symm ▸ ht
  rw [H'.2 hT]
  exact ⟨hh,ok,hT,he⟩

end MaximalFlight

end ThreeBody.Space
