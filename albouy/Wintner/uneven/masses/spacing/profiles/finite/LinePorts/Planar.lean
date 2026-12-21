module

public import LinePorts.Series

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


namespace Frame
variable (F : Frame)

set_option maxHeartbeats 1200000 in
lemma determinant (P L N : Jet) :
    bracket P L N=pc F.det * volume (F.resolve P) (F.resolve L) (F.resolve N) := by
  rw [bracket_eq]
  simp only [F.project,det,bracket_eq,F.origin,F.low,F.high,sub_zero,map_add,
    map_mul,map_sub,volume,resolve]
  ring1

lemma planar {P L N : Jet} (h : bracket P L N=0) (J : Label→Label→PS) :
    LineVary.vol (F.run J P L N)=0 := by
  rw [F.determinant] at h
  have t : pc F.det ≠ 0 := by
    intro e
    apply F.good
    change F.det=0
    simpa using congrArg (cf 0) e
  exact (mul_eq_zero.mp h).resolve_left t

end Frame

end

end LinePorts
