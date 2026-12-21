module

public import LineSpan.Early

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr

variable {E : Env} {s : Data} {x : Positions} {a p w : ℝ}

def set (E : Env) (a p w : ℝ) := change E (fun _=>p) (fun _=>w) a
def slope (E : Env) (a : ℝ) := val (edge E 0 0) pt*a+E 37/3
def width (E : Env) (a : ℝ) :=
  val (edge E 0 0) wt*a^2 +
    (-4/3*E 13*E 37+4/3*E 17*E 37+4*E 43)*a+
    (4*(E 37)^2+6*E 41)
def path (E : Env) (t : ℝ) := edge (set E t (slope E t) (width E t)) 0 0

lemma track (E : Env) : Track (edge E 0 0) (path E) pt wt := by
  refine ⟨fun _=>rfl, AtMost.affine _ _,AtMost.quadratic _ _ _,?_⟩
  intro t k i j l
  simp [path,edge,set,change,i,j,l]

lemma pitch_law (h : Ready (set E a p w) studyHalf s) (q : Law s x) (i : a≠0) :
    p=slope E a := by
  have f:=zeros h q six_checked
  unfold slope
  simp only [pt,sixth,eval_add,eval_mul,eval_rat,eval_pow,atom5,atom7,atom17,atom19,
    atom37] at f ⊢
  norm_num [set,change] at f
  apply mul_left_cancel₀ i
  push_cast
  linear_combination f/2

set_option maxHeartbeats 1500000 in
lemma width_law (h : Ready (set E a p w) studyHalf s) (q : Law s x) (i : a≠0) :
    w=width E a := by
  have f:=zeros h q seven_checked
  rw [pitch_law h q i] at f
  unfold slope at f
  unfold width
  simp only [wt,pt,seventh,eval_add,eval_mul,eval_rat,eval_pow,atom5,atom7,atom11,atom13,atom17,
    atom19,atom37,atom41,atom43] at f ⊢
  norm_num [set,change] at f
  apply mul_left_cancel₀ i
  push_cast
  linear_combination -8*f

end LineSpan
