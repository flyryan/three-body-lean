module

public import ThreeBody.SpatialSignalVirial

/-! # A binary contact forces the positive potential to diverge -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {a : ℕ → Sphere}
  {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}

open Tidal.LongRange
variable {e e' : ℝ}

lemma singular_term {r : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) (hc : ContinuousAt r t) (hr : r t = 0) (hp : ∀ᶠ s in 𝓝[≠] t, 0 < r s) :
    Tendsto (fun s => k / r s) (𝓝[≠] t) atTop := by
  have hh : Tendsto r (𝓝[≠] t) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr ▸ hc.continuousWithinAt.tendsto,hp⟩
  simpa only [Function.comp_def,div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp hh).const_mul_atTop hk

lemma spike (h : Physical M e f t) (hs : ¬ Sundman.ordinary (f t)) :
    Tendsto (fun y => M.binding (f y)) (𝓝[≠] t) atTop := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.grav
  rw [ordinary_edges] at hs
  simp only [not_and_or,not_ne_iff] at hs
  have ho := h.isolated.mono fun _ hu => (ordinary_edges _).mp hu
  rcases hs with hx|hx|hx
  · have hr := singular_term (show 0 < M.G*M.m₁*M.m₂ by positivity)
      (h.cont.snd.fst.sub h.cont.fst).norm
      (show ‖(f t).2.1-(f t).1‖ = 0 by rw [hx,norm_zero])
      (ho.mono fun _ hu => norm_pos_iff.mpr hu.1)
    refine tendsto_atTop_mono (fun u => ?_) hr
    unfold Masses.binding
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · have hr := singular_term (show 0 < M.G*M.m₂*M.m₃ by positivity)
      (h.cont.snd.snd.sub h.cont.snd.fst).norm
      (show ‖(f t).2.2-(f t).2.1‖ = 0 by rw [hx,norm_zero])
      (ho.mono fun _ hu => norm_pos_iff.mpr hu.2.1)
    refine tendsto_atTop_mono (fun u => ?_) hr
    unfold Masses.binding
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · have hr := singular_term (show 0 < M.G*M.m₁*M.m₃ by positivity)
      (h.cont.fst.sub h.cont.snd.snd).norm
      (show ‖(f t).1-(f t).2.2‖ = 0 by rw [hx,norm_zero])
      (ho.mono fun _ hu => norm_pos_iff.mpr hu.2.2)
    refine tendsto_atTop_mono (fun u => ?_) hr
    unfold Masses.binding
    rw [norm_sub_rev (f u).2.2 (f u).1]
    exact le_add_of_nonneg_left (by positivity)

end ThreeBody.Space.Signal
