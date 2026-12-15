module

public import ThreeBody.SpaceFlyoutObserve

/-! # Meaning of the detector along a maximal physical solution -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect
open Tidal.Detection (Hyperbolic eventual_iff)
variable {M : Masses} {e t u : ℝ} {z : ℝ → Phase} {D : Set ℝ}
  {Q V P Z : Triple3} {f : ℝ → Triple3} {s : System}

lemma shifted_test (x y : E) (P Z : Triple3) :
    Tidal.Detection.Test M (shiftBy x P) (shiftBy y Z) ↔ Tidal.Detection.Test M P Z := by
  simp only [Tidal.Detection.Test,Tidal.Detection.observer,Tidal.spin,pair,shiftBy,diag,Prod.fst_add,
    Prod.snd_add,add_sub_add_right_eq_sub]

lemma ordinary_of_test (h : Tidal.Detection.Test M P Z) : Sundman.ordinary P := by
  obtain ⟨_,k⟩ := h.check
  exact k.zone.ordinary

lemma globe_valid (H : Run M e z) (u : ℝ) :
    Valid M e (unpack (globe M e z u)) := by
  rw [globe_eval,unpack_packed]
  exact H.valid _

lemma globe_mem (H : Run M e z) (u : ℝ) :
    stamp (globe M e z u) ∈ lifetime M e z := by
  rw [←H.globe_range]
  exact mem_range_self u

/-- The physical observation uses three velocities only at regular
instants, and is independent of the inertial frame. -/
theorem globe_iff (H : Run s.physical e z) (a b : E) (u : ℝ) :
    Seen s (unpack (globe s.physical e z u)) ↔
      Tidal.Detection.Test s.physical
        (path s.physical e z a b (stamp (globe s.physical e z u)))
        (deriv (path s.physical e z a b) (stamp (globe s.physical e z u))) := by
  let t := stamp (globe s.physical e z u)
  have ht := globe_mem H u
  have hp : pos s.physical (unpack (globe s.physical e z u)) = orbit s.physical e z t :=
    H.globe_positions u
  have ho : Sundman.ordinary (path s.physical e z a b t) ↔
      0 < vol (unpack (globe s.physical e z u)) := by
    rw [path,shift_ordinary,←hp,(globe_valid H u).ordinary]
  have hv (h : Sundman.ordinary (path s.physical e z a b t)) :
      deriv (path s.physical e z a b) t = velocity s.physical e z b t :=
    (H.newton ht h).1.deriv
  have step (h : Sundman.ordinary (path s.physical e z a b t)) :
      Tidal.Detection.Test s.physical (path s.physical e z a b t) (deriv (path s.physical e z a b) t) ↔
      Tidal.Detection.Test s.physical (pos s.physical (unpack (globe s.physical e z u)))
        (vel s.physical (unpack (globe s.physical e z u))) := by
    rw [hv h,path,velocity,shifted_test,hp,H.globe_velocities]
  exact ⟨fun h => (step (ho.mpr h.1)).mpr h.2,
    fun h => ⟨ho.mp (ordinary_of_test h),(step (ordinary_of_test h)).mp h⟩⟩

lemma solution_eq (H : Start M Q V z) (H₀ : Sundman.ordinary Q) (A : MaximalFlight M Q V D f)
    (ht : t ∈ lifetime M (M.energyOf Q V) z) :
    t ∈ D ∧ solution M Q V z t = f t ∧ deriv (solution M Q V z) t = deriv f t := by
  obtain ⟨he,hf⟩ := (H.maximal H₀).unique A
  have hu : solution M Q V z =ᶠ[𝓝 t] f :=
    hf.eventuallyEq_of_mem ((H.maximal H₀).flight.isOpen.mem_nhds ht)
  exact ⟨he ▸ ht,hf ht,hu.deriv_eq⟩

theorem physical_at (H : Start s.physical Q V z) (H₀ : Sundman.ordinary Q)
    (A : MaximalFlight s.physical Q V D f) (u : ℝ) :
    let w := globe s.physical (s.physical.energyOf Q V) z u
    stamp w ∈ D ∧ (Seen s (unpack w) ↔ Tidal.Detection.Test s.physical (f (stamp w)) (deriv f (stamp w))) := by
  obtain ⟨ht,hp,hv⟩ := solution_eq H H₀ A (globe_mem H.motion u)
  refine ⟨ht,?_⟩
  rw [←hp,←hv]
  exact globe_iff H.motion _ _ _

end Detect
end Enclosures

end ThreeBody.Space
