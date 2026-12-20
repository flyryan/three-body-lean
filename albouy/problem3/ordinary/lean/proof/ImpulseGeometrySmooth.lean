import ImpulseGeometryTest

/-! Differentiability of the readings at a separated velocity with positive transverse height. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}
variable {p : State} {i : Fin 8 → ℝ} {A : Point → Point} {e : Edge} {c : Edge → ℝ}

private lemma read_edge {f : State → Point}
    (h : DifferentiableAt ℝ f p) (e : Edge) :
    DifferentiableAt ℝ (fun x => edgeAt (f x) e) p := by
  apply differentiableAt_pi.mpr
  intro i
  cases e with
  | x => simp only [at_x]; exact differentiableAt_pi.mp h _
  | y => simp only [at_y]; exact differentiableAt_pi.mp h _
  | z =>
    simp only [at_z,Pi.add_apply,at_x,at_y]
    exact (differentiableAt_pi.mp h _).add (differentiableAt_pi.mp h _)

private lemma read_dot {f g : State → V ℝ} (a : DifferentiableAt ℝ f p)
    (b : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun x => f x ⋆₃ g x) p := by
  have d (i) := (differentiableAt_pi.mp a i).mul (differentiableAt_pi.mp b i)
  exact ((d 0).add (d 1)).add (d 2)

private lemma quotient {f g : State → ℝ} (a : DifferentiableAt ℝ f p)
    (b : DifferentiableAt ℝ g p) (n : g p ≠ 0) :
    DifferentiableAt ℝ (fun x => f x / g x) p := by
  simp only [div_eq_mul_inv]
  exact a.mul (b.inv n)

private lemma read_normal {f g : State → V ℝ} (a : DifferentiableAt ℝ f p)
    (b : DifferentiableAt ℝ g p) (n : f p ≠ 0) :
    DifferentiableAt ℝ (fun x => normal (f x) (g x)) p :=
  b.sub ((quotient (g:=fun x => f x ⋆₃ f x) (read_dot a b) (read_dot a a) (self_ne n)).smul a)

theorem smooth (a : DifferentiableAt ℝ A p.2) (n : edgeAt p.2 e ≠ 0)
    (h : 0 < height A e p) (c : Edge → ℝ) :
    DifferentiableAt ℝ (weight c e) p ∧ DifferentiableAt ℝ (shift A e) p ∧
      DifferentiableAt ℝ (height A e) p := by
  have v := read_edge (p:=p) differentiableAt_snd e
  have b : DifferentiableAt ℝ (B e) p := read_normal v (read_edge differentiableAt_fst e) n
  have d : DifferentiableAt ℝ (D A e) p :=
    read_normal v (read_edge (a.comp p differentiableAt_snd) e) n
  have l := read_dot d d
  have g : DifferentiableAt ℝ (shift A e) p := quotient
    (g:=fun x => D A e x ⋆₃ D A e x) (read_dot b d) l (high h).1
  have j : DifferentiableAt ℝ (fun u : State => len (edgeAt u.2 e)) p :=
    (read_dot v v).sqrt (self_ne n)
  exact ⟨quotient (g:=fun u => len (edgeAt u.2 e))
    (differentiableAt_const (c e)) j ((length_pos_iff _).mpr n),g,
    (quotient (g:=fun x => D A e x ⋆₃ D A e x) (read_dot b b) l (high h).1).sub (g.pow 2)⟩

end
end Three.ImpulseGeometry
