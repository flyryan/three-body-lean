import ImpulseSieveLine

/-! Positivity, separation of monic quadratics and mass-independent eligibility. -/
namespace Three.ImpulseSieve
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable {q v : Point} {e f : Edge} {x y w n : V ℝ} {c : ℝ}

private lemma scaled {P D A X Y c : ℝ} (p : P=A*c) (h : D>0) (s : X ≠ 0)
    (r : A>0) (b : Y*X-P=A*D) :
    0 < Y/X-P/X^2 ∧ (P/X^2) / (Y/X-P/X^2)=c/D := by
  have e : Y/X-P/X^2 = (A*D)/X^2 := by
    field_simp
    linear_combination b
  rw [e,p]
  exact ⟨div_pos (mul_pos r h) (sq_pos_of_ne_zero s), by field_simp⟩

lemma Pass.ratio (h : Pass q v) (m : Data) (e : Edge) :
    0 < height (PathForce.A m) e (q,v) ∧
    (shift (PathForce.A m) e (q,v))^2 / height (PathForce.A m) e (q,v) =
    numer (pole v) (edgeAt v e) (edgeAt q e) /
    denom (pole v) (edgeAt v e) (edgeAt q e) := by
  obtain ⟨k,hk,eq⟩ := h.direction m e
  have w := h.moves e
  have c : pole v ⋆₃ edgeAt q e ≠ 0 := h.above e
  have l := positive w c
  have r := sq_pos_of_ne_zero hk
  obtain ⟨a,b⟩ := two_forms w (pole_perp v e) (edgeAt q e) k
  rw [←eq] at a b
  have d : D (PathForce.A m) e (q,v) ≠ 0 := by
    intro z
    rw [z,cross_zero,zero_dot] at b
    exact (mul_pos r l).ne b
  rw [cross_sq] at b
  simp only [height,shift,div_pow]
  exact scaled a l (self_ne d) r b

theorem Pass.eligible (h : Pass q v) (m : Data) : Eligible m (q,v) := by
  refine ⟨h.nonzero,fun e => (h.ratio m e).1,factors_pos m,?_,ImpulseBridge.force m h.nonzero⟩
  intro e f hef
  by_contra! hn
  have w := (h.ratio m e).2
  rw [hn.1,hn.2,(h.ratio m f).2] at w
  have dp (g : Edge) : denom (pole v) (edgeAt v g) (edgeAt q g) ≠ 0 :=
    (positive (h.moves g) (h.above g)).ne'
  exact h.some_gap e f hef (sub_eq_zero.mpr ((div_eq_div_iff (dp e) (dp f)).mp w.symm))

end
end Three.ImpulseSieve
