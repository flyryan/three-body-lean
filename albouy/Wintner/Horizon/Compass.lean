module

public import Horizon.Energy

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

/-- The coordinate y will run along the distinguished mode.
x is perpendicular to y in the limiting velocity plane. -/
structure Compass (m : Label → ℝ) (u b : Row Label ℝ) (x y n : V ℝ) (r k : ℝ) : Prop where
  frame : Ortho y x n
  normal : row u n=0
  ratio : 0<r
  offset : row b n=r • row u y
  eigen : row (force m u) y=k • row u y
  independent : tri (row u x) (row u y) (row (force m u) x)≠0
  groups : ∀ g∈catalog m u, mixed g →
    ∃ c : ℝ, act (groupK m u g) (row u y) = c • row u y

lemma normal_at {n : V ℝ} (m : Label → ℝ) (a : row u n=0) :
    row (force m u) n=0 := by rw [←applied,a,act_nil]

lemma base_change {w n : V ℝ} (hn : n ⬝ᵥ n=1) (a : row u n=0)
    (g : tri (row u x) (row u w) (row (force m u) x)≠0)
    (k : ℝ) (d : row (force m u) w=k • row u w) :
    ∃ (t y : V ℝ) (r : ℝ), Ortho y t n ∧ 0<r ∧ row u w=r • row u y ∧
       row (force m u) y=k • row u y ∧
       tri (row u t) (row u y) (row (force m u) t)≠0 := by
  let q := w+(-(n ⬝ᵥ w)) • n
  have h (p : Row Label ℝ) (b : row p n=0) : row p q=row p w := by
    rw [show q=_ from rfl,row_add,row_scale,b,smul_zero,add_zero]
  have e := normal_at m a
  rw [←h u a] at g d
  rw [←h _ e] at d
  have z : q≠0 := by intro b;exact g (by simp [tri,row,b])
  let y := Tilt.unit q
  have v : n ⬝ᵥ y=0 := by
    simp only [y,Tilt.unit,q,dotProduct_smul,dotProduct_add,hn,smul_eq_mul,
      mul_one,add_neg_cancel,mul_zero]
  have l : y ⬝ᵥ y=1 := unit_one z
  let t := n ⨯₃ y
  have f : Ortho y t n := ⟨l,by dsimp only [t]; rw [cross_dot_cross,hn,l,v,mul_one,
    zero_mul,sub_zero],hn,dot_cross_self _ _,v,dot_self_cross _ _,rfl⟩
  have r := len_pos z
  have o : row u w=len q • row u y := by
    rw [←h _ a,show y=(len q)⁻¹ • q from rfl,row_scale,smul_smul,mul_inv_cancel₀ r.ne',one_smul]
  have j : row (force m u) y=k • row u y := by
    rw [show y=(len q)⁻¹ • q from rfl,row_scale,row_scale,d,smul_comm]
  refine ⟨t,y,len q,f,r,o,j,?_⟩
  have l (p : Row Label ℝ) (b : row p n=0) :
      row p x=(x ⬝ᵥ y) • row p y+(x ⬝ᵥ t) • row p t := by
    conv_lhs => rw [f.resolve x]
    rw [row_add,row_add,row_scale,row_scale,row_scale,b,smul_zero,add_zero]
  intro bad
  apply g
  rw [h _ a,o,l _ a,l _ e,j]
  simp only [tri_add₁,tri_add₃,tri_mul₁,tri_mul₂,tri_mul₃,diag1,diag3,bad,
    mul_zero,add_zero]

end Horizon
