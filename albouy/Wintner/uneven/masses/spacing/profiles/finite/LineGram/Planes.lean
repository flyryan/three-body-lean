module

public import LineGram.Adjoint

@[expose] public section
namespace LineGram
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts Finset
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


/-- Remove the central eigenvector in the positive physical metric. -/
def share (F : Frame) (m : Col) := G m F.X F.Y / G m F.X F.X
def left (F : Frame) (m : Col) := F.Y-share F m • F.X
def right (F : Frame) (m : Col) := F.Z+share F m • F.X

variable {F : Frame} {m : Col}
local notation "u" => share F m
local notation "Y" => left F m
local notation "Z" => right F m
local notation "A" => F.params m

lemma axis (h : Chart F m) : 0<G m F.X F.X := indicated h.pos F.x0 (by simp)
lemma xY (h : Chart F m) : G m F.X F.Y = u*G m F.X F.X :=
  (div_mul_cancel₀ _ (axis h).ne').symm

lemma xZ (h : Chart F m) : G m F.X F.Z= -u*G m F.X F.X := by
  rw [←h.width,mirror,h.inward,negR,sym,xY h,neg_mul]

lemma left_perp (h : Chart F m) : G m F.X Y = 0 := by
  rw [left,minusR,scaleR,xY h,sub_self]

lemma right_perp (h : Chart F m) : G m F.X Z = 0 := by
  rw [right,plusR,scaleR,xZ h,neg_mul,neg_add_cancel]

lemma drift_parameter (h : Chart F m) : (A).b=((A).n-(A).k+1)*u := by
  apply mul_right_cancel₀ (axis h).ne'
  have r:=mirror m F.X F.X F.Z
  rw [h.inward,negR,sym m F.Z,Chart.next F m,plusR,plusR,scaleR,scaleR,scaleR,xY h,xZ h] at r
  linear_combination r

lemma left_force (h : Chart F m) : gravity m F.X Y=Z := by
  rw [left,right,map_sub,map_smul,h.inward,h.width,smul_neg,sub_neg_eq_add]

lemma right_force (h : Chart F m) : gravity m F.X Z= (-(A).n) • Y + (-(A).k) • Z := by
  rw [right,left,map_add,map_smul,h.inward,Chart.next F m,drift_parameter h]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  ring1

lemma transverse_varies (F : Frame) (m : Col) (a : ℝ) :
    Varies (right F m + a • left F m) := by
  apply varies F.z0
  simp [right,left]

end

end LineGram
