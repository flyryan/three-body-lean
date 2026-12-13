module

public import ThreeBody.SpatialRadialFit

/-! # Radius and radial acceleration on the time interval between two collapses -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

variable (C : Sundman.Arc)

def span (T : ℝ) := Ioo (T-C.period) T

def radiusAt (T t : ℝ) := C.radius (phaseAt C (T-t))
def speedAt (T t : ℝ) := -C.velocity (phaseAt C (T-t))

lemma in_span (ht : t ∈ span C T) : T-t ∈ Ioo 0 C.period :=
  ⟨sub_pos.mpr ht.2,by linarith only [ht.1]⟩

lemma radius_positive (ht : t ∈ span C T) : 0 < radiusAt C T t :=
  C.radius_pos (phase_spec C (in_span C ht)).1

lemma radius_rate (ht : t ∈ span C T) :
    HasDerivAt (radiusAt C T) (speedAt C T t) t := by
  have hp := in_span C ht
  have hu := (phase_spec C hp).1
  have hr := C.radius_pos hu
  have hl := C.speed
  have ha := (phase_rate C hp).comp t ((hasDerivAt_id' t).const_sub T)
  convert! (C.radius_deriv hu).comp t ha using 1
  unfold speedAt
  field_simp

lemma speed_change (ht : t ∈ span C T) :
    HasDerivAt (speedAt C T) (-(C.k / radiusAt C T t ^ 2)) t := by
  have hp := in_span C ht
  have hu := (phase_spec C hp).1
  have hr := C.radius_pos hu
  have hl := C.speed
  have ha := (phase_rate C hp).comp t ((hasDerivAt_id' t).const_sub T)
  convert! ((C.velocity_deriv hu).comp t ha).neg using 1
  unfold radiusAt
  field_simp

lemma arc_energy (ht : t ∈ span C T) :
    radiusAt C T t * speedAt C T t ^2 =
      2*C.e*radiusAt C T t + 2*C.k := by
  rw [speedAt,neg_sq]
  exact C.energy (phase_spec C (in_span C ht)).1

lemma radius_end (T : ℝ) : Tendsto (radiusAt C T) (𝓝[<] T) (𝓝 0) := by
  have hs : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hv : Continuous (fun t : ℝ => T-t) := continuous_const.sub continuous_id
      have hc := (hv.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T))
      rw [sub_self] at hc
      exact hc
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht
  have hh := (C.radius_cont.tendsto _).comp ((phase_end C).comp hs)
  rw [C.radius_zero] at hh
  exact hh

end RadialTime

end Horizon

end ThreeBody.Space
