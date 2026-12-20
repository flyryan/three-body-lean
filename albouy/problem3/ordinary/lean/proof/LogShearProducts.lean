import LogShearShift

/-! Finite collections of shifted analytic expressions can be tested by any polynomial. -/
namespace Three.LogShear
noncomputable section
open Filter Topology Asymptotics
variable {n : ℕ} {t u : ℝ} {f : ℝ × ℝ → ℝ} {p : FormalMultilinearSeries ℝ (ℝ × ℝ) ℝ}


variable {F H : ℝ → ℝ → ℝ}

lemma represented.const (c : ℝ) : represented (fun _ _ => c) := by
  refine ⟨0,fun _ => c,analyticAt_const,fun _ => Eventually.of_forall ?_⟩
  intro t
  rw [pow_zero,one_mul]

lemma represented.add (a : represented F) (b : represented H) :
    represented (fun s t => F s t+H s t) := by
  obtain ⟨n,f,v,k⟩ := a
  obtain ⟨m,g,d,l⟩ := b
  have r : AnalyticAt ℝ (fun x : ℝ × ℝ => x.1) 0 := analyticAt_fst
  refine ⟨n+m,fun x => f x*x.1^m+g x*x.1^n,
    (v.mul (r.pow _)).add (d.mul (r.pow _)),fun s => ?_⟩
  filter_upwards [k s,l s] with t w e
  have i : (sample t s).1=Real.exp (-t) := by simp [sample,slope]
  rw [w,e,i,pow_add]
  ring

lemma represented.mul (a : represented F) (b : represented H) :
    represented (fun s t => F s t*H s t) := by
  obtain ⟨n,f,v,k⟩ := a
  obtain ⟨m,g,d,l⟩ := b
  refine ⟨n+m,fun x => f x*g x,v.mul d,fun s => ?_⟩
  filter_upwards [k s,l s] with t w e
  rw [w,e,pow_add]
  ring

variable {ι : Type} (x : ℝ → ℝ → ι → ℝ)

lemma represented.eval (d : ∀ i, represented (fun s t => x s t i))
    (q : MvPolynomial ι ℝ) : represented (fun s t => MvPolynomial.eval (x s t) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact represented.const c
  | add p q ih jh => simp only [map_add];exact ih.add jh
  | mul_X p i ih => simp only [map_mul,MvPolynomial.eval_X];exact ih.mul (d i)

theorem polynomial (d : ∀ i, represented (fun s t => x s t i))
    (q : MvPolynomial ι ℝ) (e : ∀ᶠ t in atTop,MvPolynomial.eval (x 0 t) q=0)
    (s : ℝ) : ∀ᶠ t in atTop,MvPolynomial.eval (x s t) q=0 :=
  (represented.eval x d q).shift e s

end
end Three.LogShear
