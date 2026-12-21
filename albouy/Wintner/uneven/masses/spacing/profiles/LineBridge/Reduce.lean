module

public import LineBridge.Impulse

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

lemma Record.vanishing (r : Record U V a p w s c J P) (n : ℕ) :
    count (rows U V P) n=0 := by
  have t : count (rows U V P) n=
      xp U V/(tip U V*depth U V)*cf n (LineGuard.bracket (P .first) (P .second) (P .third)) := by
    rw [LineGuard.bracket_coeff]
    simp only [count,rows,volume_map,LineGuard.volAt,Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [t,r.planar,map_zero,mul_zero]

lemma Record.law (r : Record U V a p w s c J P) (g : Site U V) :
    Law (data U V a p w s c) (rows U V P) where
  start q := by
    have h : LineGuard.rowAt (P q) 0=initial U V q:=funext (r.table q).start
    rw [rows,h,initial_basis]
  speed q := by
    have h : LineGuard.rowAt (P q) 1=speed U V s p q:=funext (r.table q).offset
    rw [rows,h,g.speed_col]
  step q i _ e := r.step g q i e
  planar := r.vanishing

/-- In mass and transverse units given by the nonsymmetric chart, a planar
force record on an exceptional direction is inconsistent. -/
theorem exclude (r : Record U V a p w s c J P) (g : Site U V)
    (h : exceptional s c) (ha : a≠0) (hw : 0≤w)
    (f : 0<atPoint U V Pencil.flat)
    (z : ∀ x,0<Pencil.quadratic U V x ∨ Pencil.cubic U V x<0) : False :=
  impossible g h ha hw f z (r.law g)

end LineBridge
