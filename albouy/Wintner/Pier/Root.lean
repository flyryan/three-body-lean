module

public import Pier.Read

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


def rr (x : ℝ) : ℝ := (√x)⁻¹

lemma positive (h : Head f (poly g)) : ∀ᶠ t in atTop, 0<f t := by
  have l : Tendsto f atTop (𝓝 1) := by simpa [poly] using h.lim
  exact l.eventually (lt_mem_nhds zero_lt_one)

lemma rr_eq {x : ℝ} (hx : 0<x) : (rr x)^2*x=1 := by
  rw [rr,inv_pow,Real.sq_sqrt hx.le,inv_mul_cancel₀ hx.ne']

lemma vanish_power (b : BranchOK g) : (invr g)^2*poly g=1 := by
  rw [←b.square,←mul_pow,mul_comm,b.inverse,one_pow]

lemma nz_root (b : BranchOK g) : invr g≠0 := by
  intro h
  have q := b.inverse
  rw [h,mul_zero] at q
  exact zero_ne_one q

lemma nz_nat {n : ℕ} (hn : n≠0) : (n:ps)≠0 := by
  intro h
  have c := congrArg PowerSeries.constantCoeff h
  rw [map_natCast,map_zero] at c
  exact hn (by exact_mod_cast c)

lemma half (l : Head f (poly g)) (h : Head u (poly g))
    (t : Head (fun t => t*(f t-u t)) (2*F)) :
    Twin (fun t => rr (f t)) (fun t => rr (u t))
      (dual (invr g) (-invr g^3*F)) := by
  have b := (normalized l).1
  have a : Twin f u (dual (poly g) (2*F)) := ⟨l,h,t⟩
  obtain ⟨Q,m⟩ := Twin.of_common (normalized l).2 (normalized h).2
  have v := (((m.mul m).mul a).sub (Twin.nat 1)).zero
    ((positive l).mono fun t i => sub_eq_zero.mpr (by simpa [rr,sq] using rr_eq i))
    ((positive h).mono fun t i => sub_eq_zero.mpr (by simpa [rr,sq] using rr_eq i))
  replace v := congrArg TrivSqZeroExt.snd v
  simp only [snd_sub,DualNumber.snd_mul,snd_natCast,snd_zero,fst_mul,tangent_part,primal,
    sub_zero] at v
  have z : Q= -invr g^3*F := by
    apply mul_left_cancel₀ (nz_nat (n:=2) (by decide))
    norm_num only [Nat.cast_ofNat]
    linear_combination invr g*v - 2*Q*vanish_power b
  exact z ▸ m

end Pier
