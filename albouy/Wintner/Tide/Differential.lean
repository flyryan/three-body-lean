module

public import Tide.Radical

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
variable {F H U : bk} {F' H' : cz} {n : ℕ}
local notation "der" => (PowerSeries.derivative (R:=ps))
local notation "derZ" => (PowerSeries.derivative (R:=ℂ))
section Quadratic
variable {K : Type} [CommRing K] [IsDomain K] {D L : PowerSeries K}

/-- Inverse distance equation in the formal step size. -/
lemma link (e : D*L^2=1) :
    D*(PowerSeries.derivative L)+D*PowerSeries.derivative L =
      -(PowerSeries.derivative D *L) := by
  have v := congrArg (PowerSeries.derivative (R:=K)) e
  rw [sq,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      PowerSeries.derivative_one] at v
  have z : L≠0 := by intro i;simp [i] at e
  apply mul_right_cancel₀ z
  linear_combination v

omit [IsDomain K] in
lemma top_zero (e : D*L^2=1) :
    PowerSeries.coeff 0 D * (PowerSeries.coeff 0 L)^2=1 := by
  have k := congrArg PowerSeries.constantCoeff e
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using k
end Quadratic

variable (d : Route b z R)
include d

lemma Ready.scalar (x : ℝ) (e : x≠0) (h : Ready R c p (f * pc x)) :
    Ready R c p f := by
  have t := h.smul d (Ready.cnst d x⁻¹)
  rwa [mul_left_comm,←map_mul,inv_mul_cancel₀ e,map_one,mul_one] at t

lemma Ready.half (h : Ready R c p (f+f)) : Ready R c p f := by
  apply Ready.scalar d 2 (by norm_num)
  rwa [map_ofNat,mul_two]

lemma forward (u : Ready R c (p+2*↑(n+1)) (atₑ (n+1) F)) :
    Ready R c (p+2+2*n) (atₑ n (der F)) := by
  rw [PowerSeries.coeff_derivative,mul_comm (atₑ (n+1) F)]
  exact (u.weaken (q:=p+2+2*n) (by omega)).smul d ((Ready.nat d n).add d (Ready.one d))

lemma backward (u : Ready R c (p+2+2*n) (atₑ n (der F))) :
    Ready R c (p+2*↑(n+1)) (atₑ (n+1) F) := by
  apply Ready.scalar d ((n:ℝ)+1) (by positivity)
  rw [map_add,map_natCast,map_one,←PowerSeries.coeff_derivative]
  exact u.weaken (by omega)

lemma Through.derivative (w : Through R c (n+1) p F) : Through R c n (p+2) (der F) :=
  fun _ j=>forward d (w _ (Nat.add_le_add_right j 1))

end Tide
