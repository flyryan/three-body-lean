module

public import ThreeBody.SpatialCeiling

/-! # Bounding all twenty-four regularized coordinates, including at contacts -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

def capSq (M : Masses) (e T d : ℝ) (p : Phase) :=
  let B := slopeR M e d (spectator M e d T p)
  max (sizeSq p) (B * (scaleR M p + B*T))

lemma capSq_nn (M : Masses) (e T d : ℝ) (p : Phase) : 0 ≤ capSq M e T d p :=
  (sizeSq_nonneg p).trans (le_max_left _ _)

theorem phase_limit (H : Run M e z) (ht : 0 ≤ t) (hb : clock M e z t ≤ T)
    (hd : 0 < d) (hp : ∀ u ∈ Icc 0 t, 8*d ≤ R (z u)) (hc : Clear z t) :
    sizeSq (z t) ≤ capSq M e T d (z 0) := by
  have ho (u : ℝ) (hu : u ∈ Icc 0 t) : Outside M d (spectator M e d T (z 0)) (z u) :=
    outside H hd hu.1 (fun v hv => hp v ⟨hv.1,hv.2.trans hu.2⟩)
      ((H.increasing.monotone hu.2).trans hb)
  exact (size_scale (H.valid t) hc hd (ho t (right_mem_Icc.mpr ht))).trans
    (le_max_of_le_right (mul_le_mul_of_nonneg_left (scale_bound H hd ht ho hb)
      (slope_pos M e _ hd).le))

theorem phase_bound (H : Run M e z) (ht : 0 ≤ t) (hb : clock M e z t ≤ T)
    (hd : 0 < d) (hp : ∀ u ∈ Icc 0 t, 8*d ≤ R (z u)) :
    sizeSq (z t) ≤ capSq M e T d (z 0) := by
  rcases ht.eq_or_lt with h|h
  · rw [←h]
    exact le_max_left _ _
  have hl : Tendsto (fun u => sizeSq (z u)) (𝓝[<] t) (𝓝 (sizeSq (z t))) :=
    ((sizeSq_smooth _).continuousAt.comp H.full.cont.continuousAt).continuousWithinAt
  apply le_of_tendsto hl
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds h),
    (H.clear t).filter_mono (nhdsLT_le_nhdsNE t)] with u hu hv hc
  have hu' : u ≤ t := (show u < t from hu).le
  exact phase_limit H hv ((H.increasing.monotone hu').trans hb) hd
    (fun v hw => hp v ⟨hw.1,hw.2.trans hu'⟩) hc

theorem bounded (H : Run M e z) (ht : 0 ≤ t) (hb : clock M e z t ≤ T)
    (hj : 0 < j) (he : j = spinFloor (z 0) x y) :
    let d := margin M e T j (z 0)
    8*d ≤ R (z t) ∧ sizeSq (z t) ≤ capSq M e T d (z 0) :=
  ⟨perimeter_floor H ht hb hj he,phase_bound H ht hb (margin_pos H hj T)
    (fun _ hu => perimeter_floor H hu.1 ((H.increasing.monotone hu.2).trans hb) hj he)⟩

end Horizon

end ThreeBody.Space
