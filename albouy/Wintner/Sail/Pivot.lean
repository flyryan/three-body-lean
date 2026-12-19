module

public import Sail.Pitch

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

omit [Fintype ι] in
lemma rank_one {W : Row ι ℝ} {o : ι} (r s : V ℝ)
    (k : ∀ i j,W i-W j=(X i-X j) • r+(Y i-Y j) • s)
    {α β : ℝ} (v : ∀ i,α*(X i-X o)+β*(Y i-Y o)=0) (e : α≠0) : Straight W := by
  let f := (-β/α) • r+s
  have t (i j : ι) : W i-W j=(Y i-Y j) • f := by
    have h : X i-X j=(Y i-Y j)*(-β/α) := by
      field_simp
      linear_combination v i-v j
    rw [k,h,show f=_ from rfl,smul_add,smul_smul]
  by_cases w : f=0
  · let g : V ℝ := ![1,0,0]
    exact ⟨g,fun h=>one_ne_zero (congrFun h 0),fun i j=>⟨0,by rw [t,w,smul_zero,zero_smul]⟩⟩
  exact ⟨f,w,fun i j=>⟨_,t i j⟩⟩

omit [Fintype ι] in
lemma pivot (l : ¬Straight u) (c : coordinates x y z)
    (n : ∀ i j,(u i-u j) ⬝ᵥ z=0) (o : ι) :
    ∃ i j,area o i j (angle u x) (angle u y)≠0 := by
  apply find_pivot
  let X := angle u x
  let Y := angle u y
  have k (i j : ι) : u i-u j=(Y i-Y j) • y+(X i-X j) • x := by
    have g := c _ (n i j)
    simp only [sub_dotProduct] at g
    exact g
  intro r s b
  constructor
  · by_contra d
    apply l
    exact rank_one (X:=X) (Y:=Y) x y (fun i j => (k i j).trans (add_comm _ _)) b d
  by_contra d
  apply l
  exact rank_one (X:=Y) (Y:=X) (o:=o) y x k (α:=s) (β:=r)
    (fun i=>by rw [add_comm];exact b i) d

lemma axes {n : V ℝ} (hn : n ⬝ᵥ n=1) (hy : y ⬝ᵥ y=1) (f : n ⬝ᵥ y=0)
    {r : ℝ} (e : r≠0) : coordinates (n ⨯₃ y) y (r • n) := by
  have o : Ortho y (n ⨯₃ y) n := ⟨hy,by rw [cross_dot_cross,hn,hy,f,mul_one,zero_mul,sub_zero],
    hn,dot_cross_self _ _,f,dot_self_cross _ _,rfl⟩
  intro h v
  rw [dotProduct_smul,smul_eq_mul] at v
  have j := o.resolve h
  rwa [(mul_eq_zero.mp v).resolve_left e,zero_smul,add_zero] at j

lemma default_axes (w : z≠0) : ∃ x y,coordinates x y z := by
  obtain ⟨y,d,l⟩ := Tilt.normal_one z
  have t : Tilt.unit z ⬝ᵥ Tilt.unit y=0 := by
    simp only [Tilt.unit,smul_dotProduct,dotProduct_smul,l,smul_zero]
  have e := (len_pos w).ne'
  have r := axes (unit_one w) (unit_one d) t e
  rw [show len z • Tilt.unit z=z by rw [Tilt.unit,smul_smul,mul_inv_cancel₀ e,one_smul]] at r
  exact ⟨_,_,r⟩

end Sail
