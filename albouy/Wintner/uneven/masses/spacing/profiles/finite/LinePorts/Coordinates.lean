module

public import LineZero.Physical
public import LinePairs.Count

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
abbrev Col := Label → ℝ
abbrev Cov := Col →ₗ[ℝ] ℝ
abbrev PS := PowerSeries ℝ
abbrev Jet := Label → PS
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


/-- Three scalar columns form a basis modulo joint translation. -/
structure Frame where
  X : Col
  Y : Col
  Z : Col
  origin : X 0=0
  low : Y 0=0
  high : Z 0=0
  inj : Function.Injective X
  good : bracket X Y Z ≠ 0

def side (X Y : Col) (d : ℝ) : Cov where
  toFun A := bracket X Y A/d
  map_add' A B := by rw [bracket_add₃,add_div]
  map_smul' r A := by rw [bracket_scale₃,mul_div_assoc];rfl

lemma rotate (X Y Z : Col) : bracket Y Z X=bracket X Y Z := by
  simp only [bracket_eq]
  ring1

namespace Frame

variable (F : Frame)

def det := bracket F.X F.Y F.Z
def cx := side F.Y F.Z F.det
def cy := side F.Z F.X F.det
def cz := side F.X F.Y F.det

@[simp] lemma cxX : F.cx F.X=1 := by
  change bracket F.Y F.Z F.X / F.det=1
  rw [rotate]
  exact div_self F.good

@[simp] lemma cyY : F.cy F.Y=1 := by
  change bracket F.Z F.X F.Y / F.det=1
  rw [rotate,rotate]
  exact div_self F.good

@[simp] lemma czZ : F.cz F.Z=1 := div_self F.good

@[simp] lemma cxY : F.cx F.Y=0 := by simp [cx,side,swapped]
@[simp] lemma cxZ : F.cx F.Z=0 := by simp [cx,side,swapped']
@[simp] lemma cyZ : F.cy F.Z=0 := by simp [cy,side,swapped]
@[simp] lemma cyX : F.cy F.X=0 := by simp [cy,side,swapped']
@[simp] lemma czX : F.cz F.X=0 := by simp [cz,side,swapped]
@[simp] lemma czY : F.cz F.Y=0 := by simp [cz,side,swapped']

end Frame

def Flat (v : Cov) : Prop := ∀ c : ℝ, v (fun _=>c)=0

lemma flat (X Y : Col) (d : ℝ) : Flat (side X Y d) := by
  intro c
  simp [side,bracket_eq]

lemma Frame.x0 (F : Frame) : Flat F.cx := flat _ _ _
lemma Frame.y0 (F : Frame) : Flat F.cy := flat _ _ _
lemma Frame.z0 (F : Frame) : Flat F.cz := flat _ _ _

end

end LinePorts
