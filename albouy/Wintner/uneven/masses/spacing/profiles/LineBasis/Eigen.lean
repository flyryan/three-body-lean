module

public import LineBasis.Force

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam

namespace Axes
variable {A : Axes}

lemma expansion (A : Axes) (y : Label→ℝ) :
    y=(fun _=>y 0)+A.column y .first • A.X+A.column y .second • A.T+
      A.column y .third • A.Z := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination A.line y i

lemma eigen (f : A.Fit) (y : Label→ℝ) :
    A.view .third (A.M y)= -(A.code 19)*A.view .third y := by
  have z : A.M (fun _=>y 0)=0:=by
    funext i
    simp [M,LineGuard.gravity,LineGuard.act,LineGuard.accel]
  have n : A.view .third (A.M A.X)=0 := by
    change A.column (A.M A.X) .third=0
    rw [←sample0,f.mass0]
    rfl
  have t : A.view .third (A.M A.T)=0 := by
    change A.column (A.M A.T) .third=0
    rw [←sample1,f.mass1]
  have k : A.view .third (A.M A.Z)= -(A.code 19) := by
    change A.column (A.M A.Z) .third= -(-A.sample 0 1 .third)
    rw [sampleZ,neg_neg]
  conv => lhs; rw [A.expansion y]
  simp only [map_add,map_smul,z,n,t,k,smul_eq_mul,mul_zero,zero_add]
  exact mul_comm _ _

lemma last_positive (f : A.Fit) (p : ∀ i, 0<A.mass i) : 0<A.code 19 := by
  apply damping (F:=A.view .third) p A.separate _ _ (eigen f)
  · exact fun c=>congrFun (A.common c) .third
  refine ⟨A.Z,?_⟩
  change A.column A.Z .third≠0
  rw [A.Z_col]
  exact one_ne_zero

end Axes

end LineBasis
