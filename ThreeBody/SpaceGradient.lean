module

public import ThreeBody.SpaceConstraints

/-! # The full derivative of the regularized energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

def edgeRate (A h : ℝ) (D : E) (u w x y : U) : ℝ :=
  A * (2 * ⟪u,x⟫) + h/4 * ⟪w,y⟫ + ⟪db u w x y,D⟫

def dK (M : Masses) (e : ℝ) (p v : Phase) : ℝ :=
  edgeRate (A₁ M e p) (α₁ M*r₂ p*r₃ p) (D₁ M p) p.1.1 p.2.1 v.1.1 v.2.1 +
  edgeRate (A₂ M e p) (α₂ M*r₃ p*r₁ p) (D₂ M p) p.1.2.1 p.2.2.1 v.1.2.1 v.2.2.1 +
  edgeRate (A₃ M e p) (α₃ M*r₁ p*r₂ p) (D₃ M p) p.1.2.2 p.2.2.2 v.1.2.2 v.2.2.2

lemma B_rate {u w : ℝ → U} {x y : U} (hu : HasDerivAt u x t)
    (hw : HasDerivAt w y t) :
    HasDerivAt (fun s => B (u s) (w s)) (db (u t) (w t) x y) t := by
  have h := (L_deriv hu hw).const_smul (1/2:ℝ)
  rw [smul_add] at h
  exact h

lemma K_rate (M : Masses) (e : ℝ) {v : Phase} (hz : HasDerivAt z v t) :
    HasDerivAt (fun s => K M e (z s)) (dK M e (z t) v) t := by
  have x₁ : HasDerivAt (fun s => (z s).1.1) v.1.1 t := hz.fst.fst
  have y₁ : HasDerivAt (fun s => (z s).2.1) v.2.1 t := hz.snd.fst
  have x₂ : HasDerivAt (fun s => (z s).1.2.1) v.1.2.1 t := hz.fst.snd.fst
  have y₂ : HasDerivAt (fun s => (z s).2.2.1) v.2.2.1 t := hz.snd.snd.fst
  have x₃ : HasDerivAt (fun s => (z s).1.2.2) v.1.2.2 t := hz.fst.snd.snd
  have y₃ : HasDerivAt (fun s => (z s).2.2.2) v.2.2.2 t := hz.snd.snd.snd
  have a₁ : HasDerivAt (fun s => r₁ (z s)) (2 * ⟪(z t).1.1,v.1.1⟫) t :=
    x₁.norm_sq
  have f₁ : HasDerivAt (fun s => d₁ M (z s)) (α₁ M * (2 * ⟪(z t).2.1,v.2.1⟫) / 8) t :=
    ((y₁.norm_sq.const_mul (α₁ M)).div_const 8).sub_const (c₁ M)
  have b₁' : HasDerivAt (fun s => b₁ (z s))
      (db (z t).1.1 (z t).2.1 v.1.1 v.2.1) t :=
    B_rate hz.fst.fst hz.snd.fst
  have a₂ : HasDerivAt (fun s => r₂ (z s)) (2 * ⟪(z t).1.2.1,v.1.2.1⟫) t :=
    x₂.norm_sq
  have f₂ : HasDerivAt (fun s => d₂ M (z s)) (α₂ M * (2 * ⟪(z t).2.2.1,v.2.2.1⟫) / 8) t :=
    ((y₂.norm_sq.const_mul (α₂ M)).div_const 8).sub_const (c₂ M)
  have b₂' : HasDerivAt (fun s => b₂ (z s))
      (db (z t).1.2.1 (z t).2.2.1 v.1.2.1 v.2.2.1) t :=
    B_rate hz.fst.snd.fst hz.snd.snd.fst
  have a₃ : HasDerivAt (fun s => r₃ (z s)) (2 * ⟪(z t).1.2.2,v.1.2.2⟫) t :=
    x₃.norm_sq
  have f₃ : HasDerivAt (fun s => d₃ M (z s)) (α₃ M * (2 * ⟪(z t).2.2.2,v.2.2.2⟫) / 8) t :=
    ((y₃.norm_sq.const_mul (α₃ M)).div_const 8).sub_const (c₃ M)
  have b₃' : HasDerivAt (fun s => b₃ (z s))
      (db (z t).1.2.2 (z t).2.2.2 v.1.2.2 v.2.2.2) t :=
    B_rate hz.fst.snd.snd hz.snd.snd.snd
  have g := (((a₂.mul a₃).mul f₁).add ((a₃.mul a₁).mul f₂)).add ((a₁.mul a₂).mul f₃)
  have h₁ := g.sub ((a₃.const_mul M.m₂⁻¹).mul (b₁'.inner ℝ b₂'))
  have h₂ := h₁.sub ((a₁.const_mul M.m₃⁻¹).mul (b₂'.inner ℝ b₃'))
  have h₃ := h₂.sub ((a₂.const_mul M.m₁⁻¹).mul (b₃'.inner ℝ b₁'))
  convert! h₃.sub (((a₁.mul a₂).mul a₃).const_mul e) using 1
  simp only [Pi.mul_apply,dK,edgeRate,A₁,A₂,A₃,D₁,D₂,D₃,inner_add_right,real_inner_smul_right]
  rw [real_inner_comm (db _ _ _ _) (b₁ _),real_inner_comm (db _ _ _ _) (b₂ _),
    real_inner_comm (db _ _ _ _) (b₃ _)]
  ring

end ThreeBody.Space
