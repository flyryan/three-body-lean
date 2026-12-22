import ExitInitialRemove

/-! A nonzero lowest coefficient for every nonzero law. -/
namespace Three.ExitInitial
noncomputable section
open Polynomial ExitPartial ExitRank Filter Topology 
variable {a b c L Y : Edge → ℝ} {s e t r x : ℝ} {f : MvPolynomial Edge ℝ} {F B : Polynomial Form} {d n : ℕ}


structure Initial (a b c : Edge→ℝ) (f : MvPolynomial Edge ℝ)
    (B : Polynomial Form) (d n : ℕ) : Prop where
  live : B.coeff 0≠0
  law : ∀ (s : ℝ) (L : Edge→ℝ) (t : ℝ),t≠0 →
    t^d*test s L t B=t^n*MvPolynomial.eval (query a b c s L t) f

theorem extract (a b c : Edge→ℝ) (p : f≠0) :
    ∃ B d n,Initial a b c f B d n := by
  obtain ⟨F,n,u⟩:=cover a b c f
  obtain ⟨d,B,v,w⟩:=strip (preserves u p)
  refine ⟨B,d,n,w,fun s L t e=>?_⟩
  have r:=u s L t e
  rwa [v,map_mul,map_pow,var] at r

theorem zero (h : Initial a b c f B d n) (u : t≠0)
    (w : MvPolynomial.eval (query a b c s L t) f = 0) : test s L t B=0 := by
  have g:=h.law s L t u
  rw [w,mul_zero] at g
  exact (mul_eq_zero.mp g).resolve_left (pow_ne_zero d u)

end
end Three.ExitInitial
