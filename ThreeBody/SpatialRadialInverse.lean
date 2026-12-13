module

public import ThreeBody.SpatialRadialExact

/-! # The inverse time parameter of a radial Kepler arc -/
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

/-- Inverse of the time measured from the end of one radial arc. -/
def phaseAt := Function.invFunOn C.elapsed (Icc 0 (2*π))

lemma phase_at (hu : u ∈ Icc 0 (2*π)) : phaseAt C (C.elapsed u) = u :=
  C.elapsed_strict.injOn.leftInvOn_invFunOn hu

lemma phase_spec (ht : t ∈ Ioo 0 C.period) :
    phaseAt C t ∈ Ioo 0 (2*π) ∧ C.elapsed (phaseAt C t) = t := by
  obtain ⟨u,hu,rfl⟩ := C.angle_of_time ht.1 ht.2
  rw [phase_at C (Ioo_subset_Icc_self hu)]
  exact ⟨hu,rfl⟩

lemma phase_cont (ht : t ∈ Ioo 0 C.period) : ContinuousAt (phaseAt C) t := by
  obtain ⟨hu,ht'⟩ := phase_spec C ht
  have hv := Ioo_subset_Icc_self hu
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    have hb := max_lt ha hu.1
    have hm : max a 0 ∈ Icc 0 (2*π) := ⟨le_max_right _ _,hb.le.trans hv.2⟩
    have hc := (C.elapsed_strict hm hv hb).trans_eq ht'
    filter_upwards [isOpen_Ioo.mem_nhds ht,Ioi_mem_nhds hc] with s hs hs'
    obtain ⟨hx,hx'⟩ := phase_spec C hs
    refine (le_max_left a 0).trans_lt ((C.elapsed_strict.lt_iff_lt hm
      (Ioo_subset_Icc_self hx)).mp ?_)
    rw [hx']
    exact hs'
  intro a ha
  have hb := lt_min ha hu.2
  have hm : min a (2*π) ∈ Icc 0 (2*π) := ⟨hv.1.trans hb.le,min_le_right _ _⟩
  have hc := ht'.symm.trans_lt (C.elapsed_strict hv hm hb)
  filter_upwards [isOpen_Ioo.mem_nhds ht,Iio_mem_nhds hc] with s hs hs'
  obtain ⟨hx,hx'⟩ := phase_spec C hs
  refine lt_of_lt_of_le ((C.elapsed_strict.lt_iff_lt (Ioo_subset_Icc_self hx) hm).mp ?_)
    (min_le_left _ _)
  rw [hx']
  exact hs'

lemma phase_rate (ht : t ∈ Ioo 0 C.period) :
    HasDerivAt (phaseAt C) (C.radius (phaseAt C t)/C.l)⁻¹ t := by
  refine HasDerivAt.of_local_left_inverse (phase_cont C ht) (C.elapsed_deriv _)
    (div_pos (C.radius_pos (phase_spec C ht).1) C.speed).ne' ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (phase_spec C hs).2

lemma phase_end : Tendsto (phaseAt C) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [Ioo_mem_nhdsGT C.period_pos] with t ht
    exact ha.trans (phase_spec C ht).1.1
  intro b hb
  have hb' := lt_min hb (by positivity : (0:ℝ) < 2*π)
  have hm : min b (2*π) ∈ Icc 0 (2*π) := ⟨hb'.le,min_le_right _ _⟩
  filter_upwards [Ioo_mem_nhdsGT C.period_pos,
    Ioo_mem_nhdsGT (C.elapsed_pos hb')] with t ht ht'
  obtain ⟨hx,hx'⟩ := phase_spec C ht
  refine lt_of_lt_of_le ((C.elapsed_strict.lt_iff_lt (Ioo_subset_Icc_self hx) hm).mp ?_)
    (min_le_left _ _)
  rw [hx']
  exact ht'.2

end RadialTime

end Horizon

end ThreeBody.Space
