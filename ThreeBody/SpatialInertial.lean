module

public import ThreeBody.SpatialRelative

/-! # Lifting the origin and adding a uniform drift preserve the physical laws -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

lemma Passage.cross {h k : ℝ → E} (hp : Passage h k t)
    (ha : ∀ᶠ s in 𝓝[≠] t, h s ≠ 0) {l : ℝ → E} (hl : DifferentiableAt ℝ l t) :
    Crossing h (fun s => k s + l s) t := by
  obtain ⟨hk,d,hd⟩ := hp
  refine ⟨hk.add hl,d,?_,hd⟩
  apply tendsto_nhds_unique_of_eventuallyEq hd.norm tendsto_const_nhds
  filter_upwards [ha] with s hs
  have hn := norm_pos_iff.mpr hs
  rw [unitEdge,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']

namespace Run
variable (H : Run M e z)
include H

lemma free_center (x y : E) (ht : t ∈ lifetime M e z) :
    HasDerivAt (track M (path M e z x y)) y t := by
  have hh := ((hasDerivAt_id' t).smul_const y).const_add x
  rw [one_smul] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [H.live_open.mem_nhds ht] with u hu
  exact H.path_center x y hu

lemma physical_ordinary (ht : t ∈ lifetime M e z) (hc : Sundman.ordinary (path M e z x y t)) :
    M.energyOf (path M e z x y t) (deriv (path M e z x y) t) = e ∧
    DifferentiableAt ℝ (path M e z x y) t ∧
    HasDerivAt (deriv (path M e z x y)) (M.accel (path M e z x y t)) t := by
  obtain ⟨hp,hv⟩ := H.newton ht hc
  refine ⟨?_,hp.differentiableAt,?_⟩
  · rw [hp.deriv,path,velocity,shift_energy]
    rw [path,shift_ordinary] at hc
    exact ((H.law ht).regular hc).2.1
  apply hv.congr_of_eventuallyEq
  filter_upwards [H.live_open.mem_nhds ht,
    Sundman.ordinary_near (H.path_cont x y ht) hc] with u hu h
  exact (H.newton hu h).1.deriv

theorem in_frame (x y : E) (ht : t ∈ lifetime M e z) :
    Physical M e (path M e z x y) t := by
  have G := H.law ht
  have hd := (((hasDerivAt_id' t).smul_const y).const_add x).differentiableAt
  have hh := G.isolated.mono (fun _ h => (ordinary_edges _).mp h)
  refine ⟨by rw [path,shift_spread]; exact G.apart,H.path_cont _ _ ht,
    (H.free_center _ _ ht).differentiableAt,H.physical_ordinary ht,?_,?_,?_⟩
  · intro he
    have h : (orbit M e z t).1 = (orbit M e z t).2.1 := add_right_cancel he
    have hp := (G.first h).cross (hh.mono fun _ hu => hu.1) hd
    simpa only [path,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using hp
  · intro he
    have h : (orbit M e z t).2.1 = (orbit M e z t).2.2 := add_right_cancel he
    have hp := (G.second h).cross (hh.mono fun _ hu => hu.2.1) hd
    simpa only [path,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using hp
  · intro he
    have h : (orbit M e z t).2.2 = (orbit M e z t).1 := add_right_cancel he
    have hp := (G.last h).cross (hh.mono fun _ hu => hu.2.2) hd
    simpa only [path,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub] using hp

theorem flight (x y : E) : Flight M e (lifetime M e z) (path M e z x y) :=
  ⟨H.live_open,H.live_interval.isPreconnected,at_zero _ _ _,fun _ ht => H.in_frame x y ht⟩

end Run

end ThreeBody.Space
