module

public import LineCluster.Answer

@[expose] public section
namespace LineCluster
noncomputable section
open scoped Matrix Classical
open Four LineCensus LineBalance Set Filter Topology
variable {m : Label→ℝ} {a b c d : ℝ}


def side (m : Label→ℝ) (a b : ℝ) :=
  innerFactor a b*(m 0-m 3)-outerFactor a b*(m 2-m 1)
def middleGap (m : Label→ℝ) (a b : ℝ) :=
  (m 1+m 2)*margin a b-(m 0+m 3)*loss a b a

lemma two_sums (m : Label→ℝ) (a b : ℝ) :
    let F:=draw m (row a b a)
    F 0+F 3-F 1-F 2=side m a b ∧
    (a+b+a)*(F 1-F 2)-b*(F 0-F 3)=middleGap m a b := by
  have z : radial 0=0:=by simp [radial]
  simp only [draw,Label,Fin.sum_univ_four,row,Matrix.cons_val,sub_self,z,
    zero_sub,sub_zero,add_sub_cancel_left,add_sub_cancel_right,
    show a-(a+b)= -b by ring,show a-(a+b+a)= -(a+b) by ring,
    show a+b-(a+b+a)= -a by ring,radial_neg,side,middleGap,innerFactor,outerFactor,
    margin,gain,loss]
  rw [add_comm b a]
  constructor <;> ring

lemma central_test (x : 0<a) (y : 0<b) :
    Central m a b a ↔ side m a b=0 ∧ middleGap m a b=0 := by
  let F:=draw m (row a b a)
  obtain ⟨u,v⟩:=two_sums m a b
  rw [←u,←v]
  constructor
  · rintro ⟨κ,h⟩
    have h' (i : Label) : F i+κ*row a b a i=F 0 := by
      simpa [defect,F,row] using h i 0
    have h₁ : F 1+κ*a=F 0:=h' 1
    have h₂ : F 2+κ*(a+b)=F 0:=h' 2
    have h₃ : F 3+κ*(a+b+a)=F 0:=h' 3
    change F 0+F 3-F 1-F 2=0 ∧ (a+b+a)*(F 1-F 2)-b*(F 0-F 3)=0
    rw [show F 1=F 0-κ*a by linarith,show F 2=F 0-κ*(a+b) by linarith,
      show F 3=F 0-κ*(a+b+a) by linarith]
    constructor <;> ring
  rintro ⟨r,s⟩
  let κ:=(F 0-F 3)/(a+b+a)
  have z : κ*(a+b+a)=F 0-F 3:=div_mul_cancel₀ _ (by positivity)
  have q : F 1-F 2=b*κ:=by
    apply mul_left_cancel₀ (by positivity : a+b+a≠0)
    rw [mul_left_comm, mul_comm _ κ,z]
    exact sub_eq_zero.mp s
  have h (i : Label) : defect m (row a b a) κ i=F 0 := by
    change F i+κ*row a b a i=F 0
    change F 0+F 3-F 1-F 2=0 at r
    rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
      simp only [row,Matrix.cons_val] <;> linarith only [q,z,r]
  exact ⟨κ,fun i j=>(h i).trans (h j).symm⟩

end

end LineCluster
