module

public import ThreeBody.SpaceNewtonRibbonResidual

/-! # Read the three normalized force vectors and their uniform acceleration defect -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}

noncomputable def atScale (R : ℕ) (f : Table) (x t : ℝ) := val f x t / (R:ℝ)

noncomputable def timeValue (R : ℕ) (p : Coeff) (x : ℝ) := ev p x / (R:ℝ)

noncomputable def Sheet.run (R : ℕ) (g : Sheet) := atTime R g.position
noncomputable def Sheet.speed (R : ℕ) (g : Sheet) := atTime R (nextTime g.position)
noncomputable def Sheet.bend (R : ℕ) (g : Sheet) := atTime R (nextTime (nextTime g.position))

noncomputable def Sheet.kick (g : Sheet) (x t : ℝ) : Triple3 :=
  let z := gaps (net g.position x t)
  (val g.optics.1.factor x t • z.1,
   val g.optics.2.1.factor x t • z.2.1,
   val g.optics.2.2.factor x t • z.2.2)

noncomputable def Sheet.drive (R : ℕ) (g : Sheet) (x t : ℝ) :=
  ((R:ℝ)^2)⁻¹ • g.kick x t

lemma Sheet.edge_code (g : Sheet) (i : Pair) (x t : ℝ) :
    Read3 g.layout x t (pick i g.edges) (edge i (net g.position x t)) :=
  (net_read _ _ _ _).sides.pick i

lemma Sheet.kick_code (g : Sheet) (x t : ℝ) :
    Read g.layout x t (zip3 filledForce g.edges g.lenses) (g.kick x t) := by
  have hu := (net_read g.layout g.position x t).sides
  exact ⟨hu.1.smul (val_code _ _ _ _ _),hu.2.1.smul (val_code _ _ _ _ _),
    hu.2.2.smul (val_code _ _ _ _ _)⟩

lemma Sheet.pick_drive (g : Sheet) (i : Pair) (R : ℕ) (x t : ℝ) :
    pick i (g.drive R x t) = atScale R (pick i g.optics).factor x t • edge i (g.run R x t) := by
  rw [Sheet.run,atTime,edge_smul,atScale,div_eq_mul_inv,smul_smul,Sheet.drive,
    pow_two,mul_inv,← smul_smul]
  cases i <;> simp only [pick,Sheet.kick,Prod.smul_fst,Prod.smul_snd,edge,smul_smul] <;>
    congr 1 <;> ring

lemma Sheet.defect_read (hr : 0 < R) (hl : L₀.Matches M₀) (g : Sheet) (x t : ℝ) :
    Read g.layout x t (g.defect L₀ R)
      ((((clear L₀).den:ℝ) * (R:ℝ)^2) •
        (gravity M₀ (g.drive R x t) - g.bend R x t)) := by
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [Sheet.drive,gravity_smul,Sheet.bend,atTime,smul_sub,smul_smul,smul_smul,
    show ((clear L₀).den:ℝ) * (R:ℝ)^2 * ((R:ℝ)^2)⁻¹ = (clear L₀).den by field_simp,
    show ((clear L₀).den:ℝ) * (R:ℝ)^2 * (R:ℝ)⁻¹ = (clear L₀).den * (R:ℝ) by field_simp]
  exact read_balance hl (g.kick_code x t) (net_read _ _ _ _)

def Layout.error (L : Layout) (R : ℕ) : ℚ := (L.tol:ℚ)/(R:ℚ)^2

lemma Layout.error_eq (L : Layout) (R : ℕ) :
    (L.error R : ℝ) = (L.tol:ℝ)/(R:ℝ)^2 := by
  simp [Layout.error]

theorem Sheet.linear_cost (hr : 0 < R) (hl : L₀.Matches M₀)
    (hp : 0 < g.layout.bits) (hg : g.test L₀ R = true) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    ‖gravity M₀ (g.drive R x t) - g.bend R x t‖ ≤ 3*(g.layout.error R:ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := g.defect_read hr hl x t
  obtain ⟨e₁,e₂,e₃⟩ := Sheet.vector_test hg
  have hu := join_bound (pass_bound h₁ hp e₁ hx ht) (pass_bound h₂ hp e₂ hx ht)
    (pass_bound h₃ hp e₃ hx ht)
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  have hd : 1 ≤ ((clear L₀).den:ℝ) := by exact_mod_cast clear_positive L₀
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hu
  rw [Layout.error_eq,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hd)
    (norm_nonneg _)).trans hu

end Ribbon

end Newton

end ThreeBody.Space
