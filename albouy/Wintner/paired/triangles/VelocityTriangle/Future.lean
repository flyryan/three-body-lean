module

public import VelocityTriangle.Rotate

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

/-- All equations and both velocity limits on an actual future interval.
    No constant plane orientation, even with free translation. -/
structure Future [Fintype ι] (M:ι→ℝ) (T:ℝ) (q v:ℝ→Four.Row ι ℝ)
    (a:Four.Row ι ℝ) : Prop where
  positive : 0<T
  physical : Four.Physical M (Ioi T) q v
  planar : ∀ t∈Ioi T,∃ h:V ℝ,h≠0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ h=0
  changes : ¬Four.Plane (Ioi T) q
  linear : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 a)
  velocity : Tendsto v atTop (𝓝 a)

variable [Fintype ι] {T:ℝ} {r:Four.Row ι ℝ}
lemma Future.rotate (a:Future M T q p r) (o:Ortho d f n) (g:V ℝ) :
    Future M T (fun t=>push d f n (t • g) (q t)) (fun t=>push d f n g (p t))
      (push d f n g r) := by
  refine ⟨a.positive,push_law o g a.physical,
    fun t i=>push_flat o _ _ (a.planar t i),push_turn o g a.changes,?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    have l:=((axes d f n).continuous_of_finiteDimensional.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp a.linear i)).add_const g
    apply l.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    simp only [push,Function.comp_apply,Pi.smul_apply,smul_add,map_smul,
      inv_smul_smul₀ h.ne']
  · exact tendsto_pi_nhds.mpr fun i=>
      ((axes d f n).continuous_of_finiteDimensional.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp a.velocity i)).add_const g

lemma Future.label [DecidableEq ι] (e:Fin 4 ≃ ι) {x v:ℝ→Four.Row (Fin 4) ℝ}
    {a:Four.Row (Fin 4) ℝ} (z:Future (M ∘ e) T x v a) :
    Future M T (fun t=>transport e (x t)) (fun t=>transport e (v t)) (transport e a) := by
  refine ⟨z.positive,mapped e x v z.physical,?_,still e _ z.changes,
    transit e _ _ z.linear,?_⟩
  · intro t i
    obtain ⟨n,l,f⟩:=z.planar t i
    exact ⟨n,l,fun _ _=>f _ _⟩
  · exact tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mp z.velocity (e.symm i)

end VelocityTriangle
