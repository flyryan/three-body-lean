module

public import LineBasis.Record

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

open Beam Finset
variable {i j : Label}
local notation "∆" => (A.X j-A.X i)
local notation "Aᵢ" => rel (A.X) (A.T) i j
local notation "Bᵢ" => rel (A.X) (A.Z) i j

lemma read_sq (n : ℕ) (q : Slot) :
    cf n ((P q j-P q i)^2)=∆^2*normTerm (A.rows P q) Aᵢ Bᵢ n := by
  rw [pow_two,Strait.convolve,normTerm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sub,map_sub]
  change (LineGuard.rowAt (P q) k j-LineGuard.rowAt (P q) k i)*
    (LineGuard.rowAt (P q) (n-k) j-LineGuard.rowAt (P q) (n-k) i)=_
  rw [A.relative (LineGuard.rowAt (P q) k),A.relative (LineGuard.rowAt (P q) (n-k))]
  unfold rows
  ring

lemma read_metric (n : ℕ) :
    cf n (dist w c P i j)=∆^2*normSq (A.data a p w s c) (A.rows P) Aᵢ Bᵢ n := by
  simp only [dist,map_add,PowerSeries.coeff_C_mul,read_sq (A:=A),normSq,data]
  ring

lemma Record.read_factor (r : Record A a p w s c J P) (e : i≠j) (n : ℕ) :
    cf n (J i j)=(|∆|⁻¹)^3*factorAt (A.data a p w s c) (A.rows P) n Aᵢ Bᵢ := by
  have k : ∆≠0:=sub_ne_zero.mpr (A.separate.injective.ne (Ne.symm e))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [r.base,factorAt,mul_one]
    | succ n =>
      rw [LineGuard.gap_drive (r.inverse i j e) k (r.base_sq i j),factorAt,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [ih _ (by omega),read_metric (a:=a) (s:=s) (p:=p),mul_div_cancel_left₀ _ (pow_ne_zero 2 k)]
      ring

end Axes

end LineBasis
