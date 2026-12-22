import ImpulseBridgeTerms

/-! Differentiability along the chosen slice and the variation formula for one edge. -/
namespace Three.ImpulseBridge
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry
variable {p : State} {A : Point → Point} {e : Edge} {c : Edge → ℝ}
variable {i : Input} {s : Fin 12 → ℝ}

lemma on_line {f : State → ℝ} (a : DifferentiableAt ℝ f p) (v : State) :
    HasDerivAt (fun t : ℝ => f (p + t • v)) (fderiv ℝ f p v) 0 := by
  have z : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have j : HasFDerivAt f (fderiv ℝ f p) (p + (0:ℝ) • v) := by simpa using a.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => p + t • v) 0 j z

theorem Good.regular (b : Good c A p) (t : ℝ) (e : Edge) :
    DifferentiableAt ℝ (term c A t e) p := by
  obtain ⟨x,y,z⟩ := ImpulseGeometry.smooth b.smooth (b.nonzero e) (b.hi e) c
  have u := y.const_add t
  have v := (u.pow 2).add z
  have w := x.mul (u.const_mul 2)
  have hi : ((t + shift A e p)^2 + height A e p) ≠ 0 :=
    (Impulse.base_pos (b.base e) t).ne'
  have l : DifferentiableAt ℝ (fun x => ((t + shift A e x)^2 + height A e x)⁻¹) p :=
    v.inv hi
  unfold term
  simp only [div_eq_mul_inv]
  exact w.mul l

private lemma scalar {d h w : ℝ → ℝ} (P : Impulse.Datum) (V : Impulse.Variation) (s : ℝ)
    (d0 : d 0=P.d) (h0 : h 0=P.h) (w0 : w 0=P.w)
    (x : HasDerivAt d V.d 0) (y : HasDerivAt h V.h 0) (z : HasDerivAt w V.w 0) :
    HasDerivAt (fun t => w t * (2 * (s + d t)) / ((s + d t)^2 + h t))
      (Impulse.change P V s) 0 := by
  have u := x.const_add s
  have v := (u.pow 2).add y
  have a := z.mul (u.const_mul 2)
  have r : (s + d 0)^2 + h 0 ≠ 0 := by
    rw [d0,h0]
    exact (Impulse.base_pos P s).ne'
  have j := a.div v r
  convert! j using 1
  norm_num [Impulse.change,Impulse.base,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,d0,h0,w0,mul_assoc]

theorem Good.rate (b : Good c A p) (i : Input) (s : ℝ) (e : Edge) :
    HasDerivAt (fun t : ℝ => term c A s e (p + t • slice p.2 i))
      (Impulse.change (b.base e) (b.delta e i) s) 0 := by
  obtain ⟨x,y,z⟩ := ImpulseGeometry.smooth b.smooth (b.nonzero e) (b.hi e) c
  have h : p + (0:ℝ) • slice p.2 i = p := by simp
  exact scalar (d:=fun t => shift A e (p + t • slice p.2 i))
    (h:=fun t => height A e (p + t • slice p.2 i))
    (w:=fun t => weight c e (p + t • slice p.2 i)) (b.base e) (b.delta e i) s
    (congrArg (shift A e) h) (congrArg (height A e) h) (congrArg (weight c e) h)
    (on_line y _) (on_line z _) (on_line x _)

end
end Three.ImpulseBridge
