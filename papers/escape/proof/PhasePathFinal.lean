import PhasePathQuadratic

/-! Two real axial speeds on a neighborhood determine every polynomial value at the target, even at a zero speed. -/
namespace Three.PhasePath
noncomputable section
open Filter Topology Polynomial
variable {f g w : ℝ → ℝ} {F G : ℝ → ℝ → ℝ} {s v : ℝ}

theorem LinearAfter.test {ι : Type} {z : ℝ→ℝ→ι→ℝ} (g : Regular w)
    (k : ∀ i,LinearAfter w (fun s a=>z s a i)) (p : MvPolynomial ι ℝ) :
    LinearAfter w (fun s a=>MvPolynomial.eval (z s a) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact (Regular.const c).lift
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul,MvPolynomial.eval_X]; exact a.mul (k i) g

lemma two_values {a b : ℝ} (y : 0<s) (z : ∀ v:ℝ,v^2=s→a+b*v=0) : a=0 ∧ b=0 := by
  have i:=z _ (Real.sq_sqrt y.le)
  have j:=z (-Real.sqrt s) ((neg_sq _).trans (Real.sq_sqrt y.le))
  exact ⟨by linarith,(mul_eq_zero.mp (show b*Real.sqrt s=0 by linarith)).resolve_right
    (Real.sqrt_pos.mpr y).ne'⟩

theorem LinearAfter.transfer (g : LinearAfter w F) (u : Regular w) (p : 0<w 0)
    (h : ∀ᶠ s in 𝓝 (0:ℝ), ∀ v, v^2=w s → F s v=0) (j : v^2=w 1) : F 1 v=0 := by
  obtain ⟨a,b,x,y,t⟩:=g
  have e : ∀ᶠ s in 𝓝 (0:ℝ), a s=0 ∧ b s=0:=by
    filter_upwards [h,u.cont.eventually (lt_mem_nhds p)] with s k l
    exact two_values l fun r q=>(t s r q).symm.trans (k r q)
  rw [t _ _ j,x.vanish (e.mono fun _ i=>i.1),y.vanish (e.mono fun _ i=>i.2),
    zero_mul,zero_add]

end
end Three.PhasePath
