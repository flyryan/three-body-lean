module

public import Pier.Mean

@[expose] public section
noncomputable section
namespace Pier
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

variable {f u v r s w : ℝ → ℝ}
open TrivSqZeroExt


def adj (x y : ℝ) := mean (rr x) (rr y)

lemma weight (l : Head f (poly g)) (h : Head u (poly g)) :
    Head (fun t=>adj (f t) (u t)) (invr g^5) :=
  mean_head (normalized h).1 (normalized l).2 (normalized h).2

lemma change (l : Head f (poly g)) (h : Head u (poly g)) (k : Head s (poly g))
    (c : Head (fun t => t*(f t-s t)) (2*(F+G)))
    (d : Head (fun t => t*(u t-s t)) (2*(F-G))) :
    Head (fun t=>t*(adj (f t) (u t)-adj (s t) (s t))) (-5*F*invr g^7) := by
  have x := half l k c
  have y := half h k d
  obtain ⟨Q,m⟩ := Twin.of_common (weight l h) (weight k k)
  have b := (((Twin.nat 3).mul (x.add y)).mul m)
    |>.sub (((Twin.nat 2).mul (((x.mul x).add (x.mul y)).add (y.mul y))).mul x
      |>.mul x |>.mul y |>.mul y)
  have e := b.zero (by
    filter_upwards [positive l,positive h] with t i j
    simpa only [Nat.cast_ofNat,adj] using
      mean_eq (x:=rr (f t)) (y:=rr (u t)) (by unfold rr;positivity) (by unfold rr;positivity))
    (by
      filter_upwards [positive k] with t i
      have r : 0<rr (s t) := by unfold rr;positivity
      simpa only [Nat.cast_ofNat,adj] using mean_eq r r)
  replace e := congrArg TrivSqZeroExt.snd e
  simp only [snd_sub,DualNumber.snd_mul,snd_natCast,snd_zero,snd_add,fst_mul,
    fst_add,fst_natCast,tangent_part,primal] at e
  norm_num only [Nat.cast_ofNat] at e
  have z : Q= -5*F*invr g^7 := by
    apply mul_left_cancel₀ (mul_ne_zero (nz_nat (n:=6) (by decide)) (nz_root (normalized l).1))
    norm_num only [Nat.cast_ofNat]
    linear_combination e
  rw [←z]
  exact m.variation

end Pier
