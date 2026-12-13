module

public import ThreeBody.SpatialRadialEnd

/-! # The other end of an aligned negative-energy flight -/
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

variable {C : Sundman.Arc}

lemma phase_begin (C : Sundman.Arc) :
    Tendsto (phaseAt C) (𝓝[<] C.period) (𝓝 (2*π)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    have hb := max_lt ha (by positivity : (0:ℝ) < 2*π)
    have hm : max a 0 ∈ Icc 0 (2*π) := ⟨le_max_right _ _,hb.le⟩
    have he : C.elapsed (max a 0) < C.period :=
      C.elapsed_strict hm (right_mem_Icc.mpr (by positivity)) hb
    filter_upwards [Ioo_mem_nhdsLT C.period_pos,Ioo_mem_nhdsLT he] with t ht ht'
    obtain ⟨hx,hx'⟩ := phase_spec C ht
    refine (le_max_left a 0).trans_lt ((C.elapsed_strict.lt_iff_lt hm
      (Ioo_subset_Icc_self hx)).mp ?_)
    rw [hx']
    exact ht'.1
  intro a ha
  filter_upwards [Ioo_mem_nhdsLT C.period_pos] with t ht
  exact (phase_spec C ht).1.2.trans ha

lemma radius_begin (C : Sundman.Arc) (T : ℝ) :
    Tendsto (radiusAt C T) (𝓝[>] (T-C.period)) (𝓝 0) := by
  have hs : Tendsto (fun t => T-t) (𝓝[>] (T-C.period)) (𝓝[<] C.period) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hv : Continuous (fun t : ℝ => T-t) := continuous_const.sub continuous_id
      have hc := (hv.tendsto (T-C.period)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (T-C.period)))
      rw [sub_sub_cancel] at hc
      exact hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_lt_comm.mp (show T-C.period < t from ht)
  have hh := (C.radius_cont.tendsto _).comp ((phase_begin C).comp hs)
  rw [show C.radius (2*π) = 0 by simp [Sundman.Arc.radius]] at hh
  exact hh

theorem FitsArc.past_end (h : FitsArc M X V C u) (hx : Sundman.ordinary X) (ha : Aligned M X V)
    (H : MaximalFlight M X V D f) :
    let T := instant M X V - C.period
    Tendsto f (𝓝[>] T) (𝓝 (diag (M.center X + T • M.center V))) := by
  let T := instant M X V
  have hq := ((radius_begin C T).div_const (√(M.spread X))).smul
    (tendsto_const_nhds (x := centered M X))
  have hc := ((line_deriv (M.center X) (M.center V) (T-C.period)).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Ioi (T-C.period)))
  rw [zero_div,zero_smul] at hq
  have hh : Tendsto (position C M X V T) (𝓝[>] (T-C.period))
      (𝓝 (diag (M.center X + (T-C.period) • M.center V))) := by
    have hh := hq.add hc
    rw [zero_add] at hh
    exact hh
  apply hh.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_lt_self T C.period_pos)] with t ht
  exact ((h.whole hx ha H).2 ht).symm

end RadialTime

end Horizon

end ThreeBody.Space
