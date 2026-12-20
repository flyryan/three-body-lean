module

public import Outbound.Swap

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- A shared perpendicular to two nonzero orthogonal directions and
their cross product vanishes. -/
lemma span (hx : x≠0) (hy : y≠0) (o : x ⬝ᵥ y=0)
    (a : x ⬝ᵥ n=0) (c : y ⬝ᵥ n=0) (r : (x ⨯₃ y) ⬝ᵥ n=0) : n=0 := by
  have s : x ⨯₃ y≠0 := by
    intro p
    obtain ⟨k,h⟩:=parallel hx p
    rw [h,dotProduct_smul,smul_eq_mul] at o
    rw [h,(mul_eq_zero.mp o).resolve_right (dot_pos hx).ne',zero_smul] at hy
    exact hy rfl
  obtain ⟨k,h⟩:=parallel s (show (x ⨯₃ y) ⨯₃ n=0 by
    rw [cross_cross_eq_smul_sub_smul,a,c,zero_smul,zero_smul,sub_zero])
  rw [h,dotProduct_smul,smul_eq_mul] at r
  rw [h,(mul_eq_zero.mp r).resolve_right (dot_pos s).ne',zero_smul]

/-- Two chords perpendicular to a third one in a common plane are parallel. -/
lemma aligned (hd : d≠0) (hn : n≠0) (dn : d ⬝ᵥ n=0)
    (xd : x ⬝ᵥ d=0) (yd : y ⬝ᵥ d=0) (xn : x ⬝ᵥ n=0) (yn : y ⬝ᵥ n=0) :
    x ⨯₃ y=0 := by
  by_contra s
  obtain ⟨a,ha⟩:=parallel s (show (x ⨯₃ y) ⨯₃ d=0 by
    rw [cross_cross_eq_smul_sub_smul,xd,yd,zero_smul,zero_smul,sub_zero])
  obtain ⟨b,hb⟩:=parallel s (show (x ⨯₃ y) ⨯₃ n=0 by
    rw [cross_cross_eq_smul_sub_smul,xn,yn,zero_smul,zero_smul,sub_zero])
  rw [ha,hb,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at dn
  rcases mul_eq_zero.mp dn with k|k
  · exact hd (by rw [ha,k,zero_smul])
  exact hn (by rw [hb,(mul_eq_zero.mp k).resolve_right (dot_pos s).ne',zero_smul])

lemma along (hd : d≠0) (e : d ⨯₃ x=0) : mirror d x= -x := by
  obtain ⟨a,rfl⟩:=parallel hd e
  rw [mirror,smul_dotProduct,smul_eq_mul,←mul_assoc,mul_div_cancel_right₀ _ (dot_pos hd).ne']
  module

lemma across (p : x ⬝ᵥ d=0) : mirror d x=x := by
  rw [mirror,p,mul_zero,zero_div,zero_smul,sub_zero]

lemma radial (h : mirror d x= -x) (p : d ⬝ᵥ n=0) : x ⬝ᵥ n=0 := by
  have g:=congrArg (· ⬝ᵥ n) h
  dsimp only [mirror] at g
  rw [sub_dotProduct,smul_dotProduct,p,smul_zero,neg_dotProduct] at g
  linarith

end Compass
