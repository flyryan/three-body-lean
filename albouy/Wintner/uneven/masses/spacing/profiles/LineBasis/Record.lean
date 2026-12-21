module

public import LineBasis.Observe

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam

namespace Axes
variable {A : Axes}

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {a p w s c : ℝ} {J : Label→Label→ps} {P : Slot→Label→ps}

def initial (A : Axes) : Slot→Label→ℝ
  | .first => A.X
  | _ => 0

def speed (A : Axes) (s p : ℝ) : Slot→Label→ℝ
  | .first => s • A.T
  | .second => p • A.X+A.T
  | .third => A.X

def dist (w c : ℝ) (P : Slot→Label→ps) (i j : Label) :=
  (P .first j-P .first i)^2+pc c*(P .second j-P .second i)^2+pc w*(P .third j-P .third i)^2

structure Record (A : Axes) (a p w s c : ℝ) (J : Label→Label→ps) (P : Slot→Label→ps) : Prop where
  table : ∀ k, EqualStep.Table (fun i=>a*A.mass i) 0 (a*A.rate/2) J
      (A.initial k) (A.speed s p k) (P k)
  base : ∀ i j,cf 0 (J i j)=(|A.X j-A.X i|⁻¹)^3
  inverse : ∀ i j, i≠j → J i j ^ 2 * (dist w c P i j)^3=1
  planar : LineGuard.bracket (P .first) (P .second) (P .third)=0

def rows (A : Axes) (P : Slot→Label→ps) : Positions :=
  fun b n=>A.column (LineGuard.rowAt (P b) n)

lemma initial_basis (i : Slot) :
    A.column (A.initial i)=basis i := by
  cases i
  · exact A.X_col
  · simp only [initial,zero]; funext k; cases k <;> rfl
  · simp only [initial,zero]; funext k; cases k <;> rfl

lemma multiply (a : ℝ) (y : Label→ℝ) :
    A.column (a • y)=a • A.column y := by
  simpa only [zero,add_zero] using (linearity (A:=A) y 0 a)

lemma speed_col (i : Slot) :
    A.column (A.speed s p i)=next (A.data a p w s c) i := by
  cases i
  · rw [speed,multiply,A.T_col]
    funext q
    cases q <;> simp only [next,data,triple,Pi.smul_apply,smul_eq_mul,mul_one,mul_zero]
  · rw [speed,linearity,A.T_col,A.X_col]
    funext q
    cases q <;> simp only [next,data,triple,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      mul_one,mul_zero,zero_add,add_zero]
  exact A.X_col

lemma Record.base_sq (e : Record A a p w s c J P) (i j : Label) :
    cf 0 (dist w c P i j)=(A.X j-A.X i)^2 := by
  have r (x y : ps) : cf 0 (x*y)=cf 0 x*cf 0 y := by rw [Strait.convolve];simp
  simp only [dist,sq,map_add,r,map_sub,(e.table _).start,initial,Pi.zero_apply,
    sub_zero,mul_zero,add_zero]

end Axes

end LineBasis
