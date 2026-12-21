module

public import LinePorts.Advance

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


def square (r w : ℝ) (P L N : Jet) (i j : Label) :=
  (P j-P i)^2+pc r*(L j-L i)^2+pc w*(N j-N i)^2

/-- Slope and weight have been separated in the transverse column. -/
structure Record (F : Frame) (m : Col) (r w : ℝ)
    (J : Label→Label→PS) (P L N : Jet) : Prop where
  first : EqualStep.Table m 0 (1/2) J F.X 0 P
  second : EqualStep.Table m 0 (1/2) J 0 F.Y L
  third : EqualStep.Table m 0 (1/2) J 0 F.X N
  start : ∀ i j,cf 0 (J i j)=(|F.X j-F.X i|⁻¹)^3
  law : ∀ i j,i≠j → J i j ^ 2 * square r w P L N i j ^ 3 = 1
  plane : bracket P L N = 0

namespace Record
variable {F : Frame} {m : Col} {r w : ℝ}
  {J : Label→Label→PS} {P L N : Jet}

lemma initial (h : Record F m r w J P L N) (i : Edge) :
    cf 0 (F.unit J i)=1 := by
  have a := abs_ne_zero.mpr (sub_ne_zero.mpr (F.inj.ne (Ne.symm i.property)))
  rw [Frame.unit,edges,PowerSeries.coeff_C_mul,h.start,←mul_pow,mul_inv_cancel₀ a,one_pow]

lemma length (F : Frame) (m : Col) (i : Edge) (r w : ℝ) (J : Label→Label→PS) (P L N : Jet) :
    square r w P L N i.val.1 i.val.2 =
      (pc (F.X i.val.2-F.X i.val.1))^2 * rad (F.table m) (F.run J P L N) r w i := by
  have e (A : Jet) := F.on_pair A m i
  simp only [square,←e,rad,Frame.run]
  ring1

lemma rule (h : Record F m r w J P L N) (i : Edge) :
    (rad (F.table m) (F.run J P L N) r w i)^3 * (F.unit J i)^2=1 := by
  have t:=h.law _ _ i.property
  rw [length F m i r w J] at t
  rw [Frame.unit,edges,mul_pow,←map_pow,←pow_mul,show 3*2=6 by decide,
    Even.pow_abs (by decide : Even 6),map_pow]
  convert t using 1
  ring1

end Record

end

end LinePorts
