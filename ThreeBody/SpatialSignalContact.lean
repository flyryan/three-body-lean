module

public import ThreeBody.SpatialSignalSpike

/-! # Binary contact times are visible in the scalar record alone -/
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

/-- Half the second derivative, used on a punctured neighborhood. -/
def bend (y : ℝ → ℝ) := deriv (fun u => deriv y u / 2)

lemma bend_near (H : Flight M e D f) (ht : t ∈ D) :
    bend (inertiaAt M f) =ᶠ[𝓝[≠] t] fun y => 2*e+M.binding (f y) := by
  filter_upwards [(H.laws _ ht).isolated,
    mem_nhdsWithin_of_mem_nhds (H.isOpen.mem_nhds ht)] with y hy hD
  exact (change_rate H hD hy).deriv

lemma smooth_binding (h : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    ContinuousAt (fun y => M.binding (f y)) t := by
  obtain ⟨h₁,h₂,h₃⟩ := (ordinary_edges _).mp ho
  unfold Masses.binding
  have hr := h.cont
  exact ((continuousAt_const.div (hr.snd.fst.sub hr.fst).norm (norm_ne_zero_iff.mpr h₁)).add
    (continuousAt_const.div (hr.snd.snd.sub hr.snd.fst).norm (norm_ne_zero_iff.mpr h₂))).add
    (continuousAt_const.div (hr.snd.snd.sub hr.fst).norm
      (by simpa only [Pi.sub_apply,norm_sub_rev (f t).2.2 (f t).1] using
        (norm_ne_zero_iff.mpr h₃)))

theorem contact_iff (H : Flight M e D f) (ht : t ∈ D) :
    ¬ Sundman.ordinary (f t) ↔ Tendsto (bend (inertiaAt M f)) (𝓝[≠] t) atTop := by
  rw [tendsto_congr' (bend_near H ht)]
  refine ⟨fun hs => tendsto_const_nhds.add_atTop (spike (H.laws _ ht) hs),fun hs ho => ?_⟩
  exact not_tendsto_nhds_of_tendsto_atTop hs _
    (tendsto_const_nhds.add (smooth_binding (H.laws _ ht) ho).continuousWithinAt.tendsto)

theorem same_contacts (H : Flight M e D f) (K : Flight N e' F g)
    (ht : t ∈ D ∩ F) (he : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g) :
    Sundman.ordinary (f t) ↔ Sundman.ordinary (g t) := by
  have hh : bend (inertiaAt M f) =ᶠ[𝓝 t] bend (inertiaAt N g) :=
    (he.deriv.div (EventuallyEq.rfl : (fun _ : ℝ => (2:ℝ)) =ᶠ[𝓝 t] _)).deriv
  rw [←not_iff_not,contact_iff H ht.1,contact_iff K ht.2]
  exact tendsto_congr' (hh.filter_mono nhdsWithin_le_nhds)

end ThreeBody.Space.Signal
