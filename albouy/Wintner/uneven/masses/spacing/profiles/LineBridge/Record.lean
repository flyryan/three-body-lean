module

public import LineBridge.Base
public import LineBridge.Seed
public import LineGuard.EdgesDrive

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {a p w s c : ℝ} {J : Label→Label→ps} {P : Slot→Label→ps}

def initial (U V : ℝ) : Slot→Label→ℝ
  | .first => X U V
  | _ => 0

def speed (U V s p : ℝ) : Slot→Label→ℝ
  | .first => s • T U V
  | .second => p • X U V+T U V
  | .third => X U V

def dist (w c : ℝ) (P : Slot→Label→ps) (i j : Label) :=
  (P .first j-P .first i)^2+pc c*(P .second j-P .second i)^2+pc w*(P .third j-P .third i)^2

structure Record (U V a p w s c : ℝ) (J : Label→Label→ps) (P : Slot→Label→ps) : Prop where
  table : ∀ k, EqualStep.Table (fun i=>a*mass U V i) 0 (a*atPoint U V Pencil.l/2) J
      (initial U V k) (speed U V s p k) (P k)
  base : ∀ i j,cf 0 (J i j)=(|X U V j-X U V i|⁻¹)^3
  inverse : ∀ i j, i≠j → J i j ^ 2 * (dist w c P i j)^3=1
  planar : LineGuard.bracket (P .first) (P .second) (P .third)=0

def rows (U V : ℝ) (P : Slot→Label→ps) : Positions :=
  fun b n=>column U V (LineGuard.rowAt (P b) n)

lemma initial_basis (i : Slot) :
    column U V (initial U V i)=basis i := by
  cases i
  · exact X_col
  · simp only [initial,zero]; funext k; cases k <;> rfl
  · simp only [initial,zero]; funext k; cases k <;> rfl

lemma multiply (a : ℝ) (y : Label→ℝ) :
    column U V (a • y)=a • column U V y := by
  simpa only [zero,add_zero] using (linearity (U:=U) (V:=V) y 0 a)

lemma Site.speed_col (g : Site U V) (i : Slot) :
    column U V (speed U V s p i)=next (data U V a p w s c) i := by
  cases i
  · rw [speed,multiply,g.T_col]
    funext q
    cases q <;> simp only [next,data,triple,Pi.smul_apply,smul_eq_mul,mul_one,mul_zero]
  · rw [speed,linearity,g.T_col,X_col]
    funext q
    cases q <;> simp only [next,data,triple,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      mul_one,mul_zero,zero_add,add_zero]
  exact X_col

lemma Record.base_sq (e : Record U V a p w s c J P) (i j : Label) :
    cf 0 (dist w c P i j)=(X U V j-X U V i)^2 := by
  have r (x y : ps) : cf 0 (x*y)=cf 0 x*cf 0 y := by rw [Strait.convolve];simp
  simp only [dist,sq,map_add,r,map_sub,(e.table _).start,initial,Pi.zero_apply,
    sub_zero,mul_zero,add_zero]

end LineBridge
