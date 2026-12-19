module

public import Outbound.Offsets

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {q v : ℝ → Row ι ℝ}
  {a t : ℝ} {I : Set ℝ}

lemma run_apart (e : Apart u) (l : Tendsto (atScale q) atTop (𝓝 u)) :
    ∀ᶠ t in atTop,Apart (q t) := by
  refine eventually_all.mpr fun i=>eventually_all.mpr fun j=>?_
  by_cases h : i=j
  · exact .of_forall fun _ z => (z h).elim
  have f := (tendsto_pi_nhds.mp l i).sub (tendsto_pi_nhds.mp l j)
  filter_upwards [f.eventually_ne (sub_ne_zero.mpr (e i j h))] with t z _ d
  apply z
  simp [atScale,d]

lemma acceleration {h : ℝ → Row ι ℝ} (l : Solution (force m) u b h a)
    (z : 0<t) (e : clock t∈Ioo 0 a) :
    HasDerivAt (speed (force m) u b h) (force m (position (force m) u b h t)) t := by
  convert l.second z e using 1
  funext i j
  rw [←force_scale (position (force m) u b h) m i j z,atScale,position,
    inv_smul_smul₀ z.ne',Pi.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Prescribe all pairwise distinct outgoing velocities and arbitrary
logarithmically corrected positions. The interval may begin far in the future. -/
theorem prescribe (p : ∀ i,0<m i) (e : Apart u) (b : Row ι ℝ) :
    ∃ T q v, Separate m (Ioi T) q v u ∧ Gives m q u b := by
  obtain ⟨K,U,n,lip⟩ := (smooth_force (n:=1) m e).exists_lipschitzOnWith
  obtain ⟨a,h,l⟩ := construct b n lip
  have d : Tendsto (atScale (position (force m) u b h)) atTop (𝓝 u) := l.trend
  obtain ⟨T,w⟩ := eventually_atTop.mp ((clock_small l.pos).and (run_apart e d))
  refine ⟨T,position (force m) u b h,speed (force m) u b h,
    ⟨⟨p,isOpen_Ioi,isPreconnected_Ioi,fun t z=>(w t z.le).2,?_,?_⟩,
      eventually_gt_atTop T,e,d⟩,?_⟩
  · exact fun t z => l.first (w t z.le).1.1 (w t z.le).1.2
  · exact fun t z => acceleration l (w t z.le).1.1 (w t z.le).1.2
  intro i j
  simpa only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm (Real.log _)]
    using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp l.offset i) j

#print axioms prescribe

end Outbound
