module

public import VelocityTriangle.Orbit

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

namespace Facing

variable {d r z:ℝ}
lemma difference (z:ℝ) (x:Chart) :
    points z x 1-points z x 0=![x 0,0,0] := by
  ext i
  fin_cases i <;>simp [points]
  ring

lemma edge (z:ℝ) (x:Chart) :
    points z x 2-points z x 0=![far x,x 3,x 4] := by
  ext i
  fin_cases i <;>simp [points,far] <;>ring

lemma seen {X:ℝ→Chart} (z:ℝ) (hw:0<r)
    (lim:Tendsto (fun t=>t⁻¹ • X t) atTop (𝓝 (triangle d r)))
    (s:∀ᶠ t in atTop,t∈I) (p:∀ t∈I,0<X t 0) (q:∀ t∈I,0<X t 4) :
    ¬Four.Plane I (fun t=>points z (X t)) := by
  rintro ⟨n,u,H⟩
  obtain ⟨t,k⟩:=s.exists
  have a:=H t k 1 0
  rw [difference] at a
  simp [dotProduct,Fin.sum_univ_succ] at a
  have m:n 0=0:=a.resolve_left (p t k).ne'
  have b (s:ℝ) (e:s∈I) : X s 3*n 1+X s 4*n 2=0 := by
    have l:=H s e 2 0
    rw [edge] at l
    simpa [dotProduct,Fin.sum_univ_succ,m] using l
  have g := ((tendsto_pi_nhds.mp lim 3).mul_const (n 1)).add
    ((tendsto_pi_nhds.mp lim 4).mul_const (n 2))
  have l:triangle d r 3*n 1+triangle d r 4*n 2=0 := by
    refine tendsto_nhds_unique g (tendsto_const_nhds.congr' ?_)
    filter_upwards [s] with t ht
    simp only [Pi.smul_apply,smul_eq_mul, mul_assoc,←mul_add,b t ht,mul_zero]
  have j:n 1=0 := by simpa [triangle,hw.ne'] using l
  have h:n 2=0 := by
    have w:=b t k
    rw [j,mul_zero,zero_add] at w
    exact (mul_eq_zero.mp w).resolve_left (q t k).ne'
  exact u (funext fun i=>by fin_cases i <;> simp [m,j,h])

end Facing

end VelocityTriangle
