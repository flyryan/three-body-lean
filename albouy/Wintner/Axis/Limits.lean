module

public import Axis.Coefficients

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

macro "abt " h:term:arg l:term:arg : tactic =>
  `(tactic|
    repeat' first
      | assumption
      | exact cube_base $h $l | exact U_error $h $l | exact W_error $h $l
      | exact Approx.small le_rfl (le_of_lt $l)
      | exact Approx.const bone | exact Approx.const bzero
      | exact Approx.const (Zone.numeral $h)
      | apply Approx.mul | apply Approx.add | apply Approx.sub | apply Approx.neg
      | apply Approx.pow | refine Approx.div ?_ ?_ $l (Zone.number $h _))

variable [CharZero E] [IsAlgClosed E]

theorem F₀_error (h : Zone v B) (l : v t < 1) :
    Approx v (v t) (F₀ v t) (1) := by
  rw [show (1 : E)=1*pA (0:E) by norm_num [pA]]
  unfold F₀ pA
  abt h l

theorem F₁_error (h : Zone v B) (l : v t < 1) :
    Approx v (v t) (F₁ v t) (-1/2) := by
  rw [show (-1/2 : E)=1*(pA (0:E)*b₁ 1+pB (0:E)) by norm_num [pA, pB, b₁]]
  unfold F₁ pA pB b₁
  abt h l

theorem F₂_error (h : Zone v B) (l : v t < 1) :
    Approx v (v t) (F₂ v t) (3/8) := by
  rw [show (3/8 : E)=1*(pA (0:E)*b₂ 1 0+pB (0:E)*b₁ 1+pC (0:E)) by norm_num [pA, pB, pC, b₁, b₂]]
  unfold F₂ pA pB pC b₁ b₂
  abt h l

theorem F₃_error (h : Zone v B) (l : v t < 1) :
    Approx v (v t) (F₃ v t) (-5/16) := by
  rw [show (-5/16 : E)=1*(pA (0:E)*b₃ 1 0+pB (0:E)*b₂ 1 0+pC (0:E)*b₁ 1+pD (0:E)) by norm_num [pA, pB, pC, pD, b₁, b₂, b₃]]
  unfold F₃ pA pB pC pD b₁ b₂ b₃
  abt h l

theorem G₀_error (h : Zone v B) (l : v t < 1) :
    Approx v (v t) (G₀ v t) (-1/2) := by
  rw [show (-1/2 : E)=1*(-1/2) by norm_num]
  unfold G₀
  abt h l

theorem G₁_error (h : Zone v B) (l : v t < 1) :
    Approx v (v t) (G₁ v t) (3/4) := by
  rw [show (3/4 : E)=1*(-1/2*b₁ 1) by norm_num [b₁]]
  unfold G₁ b₁
  abt h l

theorem G₂_error (h : Zone v B) (l : v t < 1) :
    Approx v (v t) (G₂ v t) (-15/16) := by
  rw [show (-15/16 : E)=1*(-1/2*b₂ 1 0) by norm_num [b₂]]
  unfold G₂ b₂
  abt h l

theorem G₃_error (h : Zone v B) (l : v t < 1) :
    Approx v (v t) (G₃ v t) (35/32) := by
  rw [show (35/32 : E)=1*(-1/2*b₃ 1 0) by norm_num [b₃]]
  unfold G₃ b₃
  abt h l
end Axis
