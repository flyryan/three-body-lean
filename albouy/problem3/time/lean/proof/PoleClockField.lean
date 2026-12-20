import PoleClockDrift

/-! Normal form of the field and a first-order formula for the action on a germ. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {f g : ℝ × E → ℝ} {x : E}


/-- In the outer chart, the small variable satisfies s' = -s² a.
The remaining variables follow the periodic field K up to a term of order s². -/
structure Field (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  O : Set E
  op : IsOpen O
  K : E → E
  a : ℝ × E → ℝ
  B : ℝ × E → E
  ca : ∀ x ∈ O, ContinuousAt a (0,x)
  cb : ∀ x ∈ O, ContinuousAt B (0,x)
  ak : ∀ x ∈ O, a (0,x) ≠ 0
  ρ : E → ℝ
  an : AnalyticOnNhd ℝ ρ O
  inv : ∀ x ∈ O, a (0,x) * ρ x = 1
  fixed : ∀ x ∈ O, slope K ρ x = 0
  rest : ∀ x ∈ O, fderiv ℝ ρ x (B (0,x)) = 0
  j : E → ℝ
  asym : ∀ x ∈ O, HasDerivAt (fun s => a (s,x)) (j x) 0
  effect : ∀ x ∈ O, j x ≠ 0
  turns : ∀ x ∈ O, ∃ c : Cycle O K x,
    ∀ t, a (0,c.point t) = a (0,x) ∧ j (c.point t) = j x

namespace Field
variable {A : Field E} {z : ℝ × E} {u : E → ℝ}

def flow (A : Field E) (z : ℝ × E) : ℝ × E :=
  (-(z.1^2) * A.a z, A.K z.2 + z.1^2 • A.B z)

def act (A : Field E) (f : ℝ × E → ℝ) := slope A.flow f

theorem affine (A : Field E) (h : DifferentiableAt ℝ u z.2) :
    A.act (fun w => u w.2) z = slope A.K u z.2 + z.1^2 * fderiv ℝ u z.2 (A.B z) := by
  unfold act slope
  change fderiv ℝ (u ∘ Prod.snd) z (A.flow z) = _
  rw [fderiv_comp z h differentiableAt_snd, fderiv_snd]
  change fderiv ℝ u z.2 (A.K z.2 + z.1^2 • A.B z) = _
  rw [map_add,map_smul,smul_eq_mul]

theorem advance (A : Field E) (p : f =ᶠ[𝓝 z] fun w => u w.2 + w.1 * g w)
    (h : DifferentiableAt ℝ u z.2) (l : DifferentiableAt ℝ g z) :
    A.act f z = slope A.K u z.2 + z.1 * (A.act g z + z.1 *
      (fderiv ℝ u z.2 (A.B z) - A.a z * g z)) := by
  have r : DifferentiableAt ℝ (fun w : ℝ × E => u w.2) z :=
    h.comp z differentiableAt_snd
  have q := A.affine (z:=z) h
  unfold act slope at q ⊢
  have b : DifferentiableAt ℝ (fun w : ℝ × E => w.1 * g w) z := differentiableAt_fst.mul l
  rw [p.fderiv_eq,fderiv_fun_add r b,
    fderiv_fun_mul differentiableAt_fst l, fderiv_fst]
  simp only [add_apply,smul_apply,smul_eq_mul,q]
  change _ + (_ + g z * (-(z.1^2) * A.a z)) = _
  ring

theorem at_zero (A : Field E) (a : AnalyticAt ℝ f (0,x)) :
    A.act f (0,x) = slope A.K (front f) x := by
  have d := (hasFDerivAt_const (𝕜:=ℝ) (c:=(0:ℝ)) x).prodMk (hasFDerivAt_id (𝕜:=ℝ) x)
  unfold act slope
  change _ = fderiv ℝ (f ∘ Prod.mk (0:ℝ)) x (A.K x)
  rw [((a.differentiableAt.hasFDerivAt.comp x d).fderiv)]
  simp [flow]

end Field

end
end Three.PoleClock
