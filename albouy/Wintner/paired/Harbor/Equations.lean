module

public import Four.Plane
public import Tilt.Line
public import Tilt.Conserved

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
/-- Necessary equations in a plane with normal and three successive derivatives.
The third vector in the last row is the acceleration. -/
def Admits (N H K L x v a : V ℝ) : Prop :=
  N ⬝ᵥ x=0 ∧ N ⬝ᵥ a=0 ∧ H ⬝ᵥ x+N ⬝ᵥ v=0 ∧
    K ⬝ᵥ x+2*(H ⬝ᵥ v)=0 ∧ L ⬝ᵥ x+3*(K ⬝ᵥ v)+2*(H ⬝ᵥ a)=0

lemma Admits.smul (h : Admits N H K L X A B) (c : ℝ) :
    Admits N H K L (c • X) (c • A) (c • B) := by
  rcases h with ⟨i,j,k,l,m⟩
  simp only [Admits,dotProduct_smul,smul_eq_mul,i,j,mul_zero,true_and]
  exact ⟨by linear_combination c*k,by linear_combination c*l,by linear_combination c*m⟩

lemma Admits.sub (p : Admits N H K L X A B) (r : Admits N H K L Y C F) :
    Admits N H K L (X-Y) (A-C) (B-F) := by
  rcases p with ⟨i,j,k,l,m⟩
  rcases r with ⟨a,b,f,g,h⟩
  simp only [Admits,dotProduct_sub,i,j,a,b,sub_zero,true_and]
  exact ⟨by linear_combination k-f,by linear_combination l-g,by linear_combination m-h⟩

lemma Admits.add (p : Admits N H K L X A B) (r : Admits N H K L Y C F) :
    Admits N H K L (X+Y) (A+C) (B+F) := by
  simpa only [neg_one_smul,sub_neg_eq_add] using p.sub (r.smul (-1))

lemma line (k : N ⨯₃ H≠0) (p : N ⬝ᵥ X=0) (r : H ⬝ᵥ X=0)
    (s : N ⬝ᵥ Y=0) (u : H ⬝ᵥ Y=0) : X ⨯₃ Y=0 := by
  have f {A : V ℝ} (a : N ⬝ᵥ A=0) (b : H ⬝ᵥ A=0) : (N ⨯₃ H) ⨯₃ A=0 := by
    rw [cross_cross_eq_smul_sub_smul,a,b,zero_smul,zero_smul,sub_zero]
  obtain ⟨i,hi⟩:=parallel k (f p r)
  obtain ⟨j,hj⟩:=parallel k (f s u)
  rw [hi,hj,map_smul,map_smul,LinearMap.smul_apply,cross_self,smul_zero,smul_zero]

theorem rigid (h : N ⨯₃ H≠0) (e : Admits N H K L 0 X Y) (g : Admits N H K L X Z A) :
    X ⨯₃ (Y-(3:ℝ) • Z)=0 := by
  simp only [Admits,dotProduct_zero,zero_add] at e
  rcases e with ⟨_,w,r,u,b⟩
  rcases g with ⟨_,_,p,k,_⟩
  refine line h r (by linarith) ?_ ?_
  · rw [dotProduct_sub,dotProduct_smul]
    simp only [smul_eq_mul]
    linarith
  rw [dotProduct_sub,dotProduct_smul]
  simp only [smul_eq_mul]
  linarith

end Harbor
