module

public import LineBasis.Impulse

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

lemma Record.vanishing (r : Record A a p w s c J P) (n : ℕ) :
    count (A.rows P) n=0 := by
  have t : count (A.rows P) n=
      1/(2*A.det)*cf n (LineGuard.bracket (P .first) (P .second) (P .third)) := by
    rw [LineGuard.bracket_coeff]
    simp only [count,rows,volume_map,LineGuard.volAt,Finset.mul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [t,r.planar,map_zero,mul_zero]

lemma Record.law (r : Record A a p w s c J P) :
    Law (A.data a p w s c) (A.rows P) where
  start q := by
    have h : LineGuard.rowAt (P q) 0=A.initial q:=funext (r.table q).start
    rw [rows,h,initial_basis]
  speed q := by
    have h : LineGuard.rowAt (P q) 1=A.speed s p q:=funext (r.table q).offset
    rw [rows,h,speed_col]
  step q i _ e := r.step q i e
  planar := r.vanishing

end Axes

end LineBasis
