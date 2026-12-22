import ExitInitialCoordinates

/-! Clearing powers works without an a priori degree estimate. -/
namespace Three.ExitInitial
noncomputable section
open Polynomial ExitPartial ExitRank Filter Topology 
variable {a b c L Y : Edge → ℝ} {s e t r x : ℝ} {f : MvPolynomial Edge ℝ} {F B : Polynomial Form} {d n : ℕ}


def clears (a b c : Edge→ℝ) (f : MvPolynomial Edge ℝ) (F : Polynomial Form)
    (n : ℕ) :=
  ∀ (s : ℝ) (L : Edge→ℝ) (t : ℝ),t≠0 →
    test s L t F=t^n*MvPolynomial.eval (query a b c s L t) f

theorem cover (a b c : Edge→ℝ) (f : MvPolynomial Edge ℝ) :
    ∃ F n,clears a b c f F n := by
  induction f using MvPolynomial.induction_on with
  | C x =>
    refine ⟨C (MvPolynomial.C x),0,fun s L t _=>?_⟩
    rw [scalar,ExitPartial.const,RingHom.id_apply,pow_zero,one_mul,MvPolynomial.eval_C]
  | add f g p q =>
    obtain ⟨F,n,e⟩:=p
    obtain ⟨G,m,y⟩:=q
    refine ⟨X^m*F+X^n*G,n+m,fun s L t j=>?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,var,e _ _ _ j,y _ _ _ j,
      map_add,pow_add]
    ring
  | mul_X f i p =>
    obtain ⟨F,n,e⟩:=p
    refine ⟨F*atom a b c i,n+2,fun s L t j=>?_⟩
    rw [map_mul,e _ _ _ j,at_atom a b c s L j,map_mul,MvPolynomial.eval_X,pow_add]
    ring

lemma preserves (u : clears a b c f F n) (p : f≠0) : F≠0 := by
  intro w
  apply p
  apply MvPolynomial.funext
  intro Z
  let L : Edge→ℝ:=fun i=>Z i-orbit a b c 0 i
  have h : query a b c 0 L 1=Z:=by
    funext i
    simp [query,L]
  have g:=u 0 L 1 one_ne_zero
  rw [w,map_zero,h,one_pow,one_mul] at g
  exact g.symm.trans (map_zero _).symm

end
end Three.ExitInitial
