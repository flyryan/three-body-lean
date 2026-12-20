module

public import ParabolicEscape.Cartesian

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix
open Tilt
variable {v:ℝ→Chart}

lemma seen {X:ℝ→Chart} {I:Set ℝ} (lim:Tendsto (fun t=>t⁻¹ • X t) atTop (𝓝 rays))
    (s:∀ᶠ t in atTop, t∈I) (p:∀ t∈I,0<X t 0) (q:∀ t∈I,0<X t 4) :
    ¬Four.Plane I (fun t=>lift (X t)) := by
  rintro ⟨n,u,r⟩
  obtain ⟨t,w⟩:=s.exists
  have a:=r t w 1 0
  simp [lift,dotProduct,Fin.sum_univ_succ] at a
  have m:n 0=0:=a.resolve_left (p t w).ne'
  have b (s:ℝ) (e:s∈I) : X s 3*n 1+X s 4*n 2=0 := by
    have l:=r s e 2 0
    simpa [lift,dotProduct,Fin.sum_univ_succ,m] using l
  have z := ((tendsto_pi_nhds.mp lim 3).mul_const (n 1)).add
    ((tendsto_pi_nhds.mp lim 4).mul_const (n 2))
  have l:rays 3*n 1+rays 4*n 2=0 := by
    refine tendsto_nhds_unique z (tendsto_const_nhds.congr' ?_)
    filter_upwards [s] with t ht
    simp only [Pi.smul_apply,smul_eq_mul, mul_assoc,←mul_add,b t ht,mul_zero]
  have g:n 1=0 := by
    simp [rays] at l
    exact l
  have h:n 2=0 := by
    have k:=b t w
    rw [g,mul_zero,zero_add] at k
    exact (mul_eq_zero.mp k).resolve_left (q t w).ne'
  exact u (funext fun i=>by fin_cases i <;> simp [m,g,h])

theorem spread :
    (lift rays 2-lift rays 0) ⨯₃ (lift rays 3-lift rays 0)≠0 := by
  intro e
  have h:=congrFun e 2
  simp [crossProduct,lift,rays] at h
  have : (0:ℝ)<√2:=by positivity
  linarith

end ParabolicEscape
