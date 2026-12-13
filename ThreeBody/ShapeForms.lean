module

public import ThreeBody.EquilateralOnly
public import ThreeBody.EqualGeometry

/-! # Change of basis for a normalized triangle area and its first variation

For the two physical edges use their Gram matrix g. The quadratic
polynomial 2 det g has symmetric polarization mix. The same operation
applied to the fixed Gram matrix of an equilateral pair gives half the
sum of squared side lengths. The ratio is insensitive to the choice
of mass coordinates after the constant determinant factors cancel.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace ThreeBody.Round

def mix (g h : Form) := g.a*h.c+g.c*h.a-2*g.b*h.b
def gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) : Form :=
  ⟨‖x‖^2,⟪x,y⟫,‖y‖^2⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def variation (x y v w : E) : Form :=
  ⟨2*⟪x,v⟫,⟪v,y⟫+⟪x,w⟫,2*⟪y,w⟫⟩

def change (a b c d : ℝ) (g : Form) : Form :=
  ⟨a^2*g.a+2*a*b*g.b+b^2*g.c,
    a*c*g.a+(a*d+b*c)*g.b+b*d*g.c,
    c^2*g.a+2*c*d*g.b+d^2*g.c⟩

lemma mix_self (g : Form) : mix g g = 2*g.det := by
  unfold Form.det mix
  ring

lemma mix_change (a b c d : ℝ) (g h : Form) :
    mix (change a b c d g) (change a b c d h) = (a*d-b*c)^2 * mix g h := by
  unfold mix change
  ring

lemma gram_change (a b c d : ℝ) (x y : E) :
    gram (a • x + b • y) (c • x + d • y) = change a b c d (gram x y) := by
  simp only [change,gram,Form.mk.injEq,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm y x]
  constructor
  · ring
  constructor <;> ring

lemma variation_change (a b c d : ℝ) (x y v w : E) :
    variation (a • x + b • y) (c • x + d • y) (a • v + b • w) (c • v + d • w) =
      change a b c d (variation x y v w) := by
  simp only [change,variation,Form.mk.injEq,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm v x,real_inner_comm v y,
    real_inner_comm w x,real_inner_comm w y]
  constructor
  · ring
  constructor <;> ring

/-- Numerator of the rate of change of det g / (mix g h)^2 for a fixed h. -/
def numerator (g j h : Form) := mix g j * mix g h - 2*g.det*mix j h

lemma numerator_change (a b c d : ℝ) (g j h : Form) :
    numerator (change a b c d g) (change a b c d j) (change a b c d h) =
      (a*d-b*c)^4 * numerator g j h := by
  simp only [numerator,← mix_self,mix_change]
  ring

/-- With the physical time direction the velocities are minus the
outgoing tensor acting on the two columns. -/
lemma numerator_tensor (A : Form) (x y u v : E) :
    numerator (gram x y) (variation x y (-A.X x y) (-A.Y x y)) (gram u v) =
      2*(gram x y).det *
        ((‖u‖^2+‖v‖^2)*A.Q x y-(‖x‖^2+‖y‖^2)*A.Q u v) := by
  simp only [numerator,gram,variation,mix,Form.X,Form.Y,Form.Q,Form.det,inner_neg_left,
    inner_neg_right,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm y x]
  ring

end ThreeBody.Round
