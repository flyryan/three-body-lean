module

public import ThreeBody.LineWindow

/-! # The outer span and the fraction occupied by the left gap -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

/-- In these coordinates body 2 lies between bodies 1 and 3. The span
is r, the two gaps are r x and r (1-x). Time is still physical. -/
def J (M : Masses) (x : ℝ) :=
  M.m₁*M.m₃ + M.m₁*M.m₂*x^2 + M.m₂*M.m₃*(1-x)^2

def A (M : Masses) (x : ℝ) := M.m₂*(M.m₁*x-M.m₃*(1-x))
def C (M : Masses) := M.m₂*(M.m₁+M.m₃)
def V (M : Masses) (x : ℝ) := M.G*(M.m₁*M.m₂/x + M.m₂*M.m₃/(1-x) + M.m₁*M.m₃)

def g (M : Masses) (x : ℝ) :=
  M.G*(M.m₁+M.m₃+M.m₂/x^2+M.m₂/(1-x)^2)

def W (M : Masses) (x : ℝ) :=
  M.G*(-(M.m₁+M.m₂*(1-x))/x^2+(M.m₃+M.m₂*x)/(1-x)^2+M.m₁*x-M.m₃*(1-x))

def load (M : Masses) (x : ℝ) :=
  M.G*((M.m₁+M.m₂)/x^3+(M.m₂+M.m₃)/(1-x)^3+M.m₁+M.m₃)

def B (M : Masses) (x : ℝ) := load M x - 2*g M x

def dW (M : Masses) (x : ℝ) := 2*B M x+3*g M x

def dB (M : Masses) (x : ℝ) :=
  M.G*(-3*(M.m₁+M.m₂)/x^4+3*(M.m₂+M.m₃)/(1-x)^4+
    4*M.m₂/x^3-4*M.m₂/(1-x)^3)

lemma J_pos (M : Masses) (x : ℝ) : 0 < J M x := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold J
  positivity

lemma g_pos (M : Masses) (x : ℝ) : 0 < g M x := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.grav
  unfold g
  positivity

lemma B_pos (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < B M x := by
  have ha := hx.1
  have hb := sub_pos.mpr hx.2
  have ht : 0 < 1-x^3 := sub_pos.mpr (pow_lt_one₀ ha.le hx.2 (by decide : 3 ≠ 0))
  have hh : 0 < 1-(1-x)^3 :=
    sub_pos.mpr (pow_lt_one₀ hb.le (sub_lt_self _ ha) (by decide : 3 ≠ 0))
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hg := M.grav
  have he : B M x = M.G*(M.m₁*(1-x^3)/x^3+M.m₃*(1-(1-x)^3)/(1-x)^3+
      M.m₂*(1-2*x)^2*((1-x)^2+x*(1-x)+x^2)/(x^3*(1-x)^3)) := by
    unfold B load g
    field_simp
    ring
  rw [he]
  positivity

lemma dW_pos (M : Masses) (hx : x ∈ Ioo (0:ℝ) 1) : 0 < dW M x := by
  unfold dW
  have := B_pos M hx
  have := g_pos M x
  positivity

end ThreeBody.Release.Cut
