module

public import LineGuard.Linear

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {n k : ℕ} {s : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

section
variable {R : Type} [CommRing R]

def axisAt (i j : Label) : R := if i=j then 1 else 0

def tr (M : Vec R →ₗ[R] Vec R) := M (axisAt 1) 1+M (axisAt 2) 2+M (axisAt 3) 3

private lemma expand (M : Vec R →ₗ[R] Vec R) (v : Vec R) (h : v 0=0) (i : Label) :
    M v i=v 1*M (axisAt 1) i + v 2*M (axisAt 2) i + v 3*M (axisAt 3) i := by
  have e : M v=M (v 1 • axisAt 1+v 2 • axisAt 2+v 3 • axisAt 3) := by
    congr 1
    funext j
    fin_cases j <;> norm_num [axisAt,h]
  rw [e,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

set_option maxHeartbeats 1200000 in
lemma derived (M : Vec R →ₗ[R] Vec R) (h : ∀ W, M W 0=0) {X Y Z : Vec R}
    (u : X 0=0) (v : Y 0=0) (w : Z 0=0) :
    bracket (M X) Y Z + bracket X (M Y) Z + bracket X Y (M Z)=tr M * bracket X Y Z := by
  simp only [bracket_eq,tr,h,u,v,w,sub_zero,expand M X u,expand M Y v,expand M Z w]
  ring

lemma bracket_scale₁ (X Y Z : Vec R) (c : R) :
    bracket (c • X) Y Z=c*bracket X Y Z := by rw [bracket,bracket,slice_scale,tri_mul₁]

lemma bracket_scale₂ (X Y Z : Vec R) (c : R) :
    bracket X (c • Y) Z=c*bracket X Y Z := by rw [bracket,bracket,slice_scale,tri_mul₂]

lemma bracket_scale₃ (X Y Z : Vec R) (c : R) :
    bracket X Y (c • Z)=c*bracket X Y Z := by rw [bracket,bracket,slice_scale,tri_mul₃]

lemma bracket_add₂ (X Y Z W : Vec R) :
    bracket X (Y+W) Z=bracket X Y Z+bracket X W Z := by
  simp only [bracket,slice_add,tri_add₂]

lemma bracket_add₃ (X Y Z W : Vec R) :
    bracket X Y (Z+W)=bracket X Y Z+bracket X Y W := by
  simp only [bracket,slice_add,tri_add₃]

lemma bracket_anti (X Y Z : Vec R) : bracket X Y Z= -bracket X Z Y :=
  anti _ _ _

lemma swapped (X Y : Vec R) : bracket X Y X=0 := diag2 _ _
lemma swapped' (X Y : Vec R) : bracket X Y Y=0 := diag3 _ _
end

lemma twice {X Y : Vec ℝ} (g : gravity m X X = (-l) • X)
    (h : X 0=0) (k : Y 0=0) :
    bracket X Y (gravity m X (gravity m X Y))=(tr (gravity m X)+l)*bracket X Y (gravity m X Y) := by
  have z:=derived (gravity m X) (act_fix m (baseEdges X)) h k (show gravity m X Y 0=0 from act_fix ..)
  change bracket (gravity m X X) Y (gravity m X Y) + bracket X (gravity m X Y) (gravity m X Y) +
    bracket X Y (gravity m X (gravity m X Y))=_ at z
  rw [g,bracket_scale₁,swapped'] at z
  linarith

end LineGuard
