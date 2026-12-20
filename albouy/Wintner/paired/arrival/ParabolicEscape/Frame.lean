module

public import ParabolicEscape.Arrangement

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix
open Tilt
variable {ι:Type} {G:ℝ} {m:ι→ℝ} {I:Set ℝ}

/-- The four labels are supplied in the order o,i,j,k. -/
def transport (e:Fin 4 ≃ ι) (q:Four.Row (Fin 4) ℝ) : Four.Row ι ℝ :=
  fun i=>q (e.symm i)

@[simp] lemma labelled (e:Fin 4 ≃ ι) (q:Four.Row (Fin 4) ℝ) (i:Fin 4) :
    transport e q (e i)=q i := by simp [transport]

lemma mapped [Fintype ι] [DecidableEq ι] (e:Fin 4 ≃ ι) (q v:ℝ→Four.Row (Fin 4) ℝ)
    (p:Four.Physical (m ∘ e) I q v) :
    Four.Physical m I (fun t=>transport e (q t)) (fun t=>transport e (v t)) := by
  have g (x:Four.Row (Fin 4) ℝ) (i:ι) :
      Four.force m (transport e x) i =
      Four.force (m ∘ e) x (e.symm i) := by
    unfold Four.force
    rw [←Equiv.sum_comp e]
    simp only [Function.comp_apply,labelled]
    rfl
  refine ⟨?_,p.open_time,p.interval,?_,?_,?_⟩
  · intro l
    simpa using p.mass (e.symm l)
  · intro t r l i w
    exact p.apart t r _ _ (fun e₁=>w (e.symm.injective e₁))
  · intro t r
    rw [hasDerivAt_pi]
    exact fun i=>hasDerivAt_pi.mp (p.first t r) (e.symm i)
  · intro t r
    rw [hasDerivAt_pi]
    intro i
    rw [g]
    exact hasDerivAt_pi.mp (p.second t r) (e.symm i)

lemma transit (e:Fin 4 ≃ ι) (q:ℝ→Four.Row (Fin 4) ℝ) (Q:Four.Row (Fin 4) ℝ)
    (p:Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 Q)) :
    Tendsto (fun t=>t⁻¹ • transport e (q t)) atTop (𝓝 (transport e Q)) := by
  exact tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mp p (e.symm i)

lemma still (e:Fin 4 ≃ ι) (q:ℝ→Four.Row (Fin 4) ℝ)
    (n:¬Four.Plane I q) : ¬Four.Plane I (fun t=>transport e (q t)) := by
  rintro ⟨u,a,s⟩
  apply n
  exact ⟨u,a,fun t h i j=>by simpa using s t h (e i) (e j)⟩

end ParabolicEscape
