module

public import LineBridge.Record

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

open Beam Finset
variable {i j : Label}
local notation "∆" => (X U V j-X U V i)
local notation "Aᵢ" => rel (X U V) (T U V) i j
local notation "Bᵢ" => rel (X U V) (Z U V) i j

lemma Site.read_sq (h : Site U V) (n : ℕ) (q : Slot) :
    cf n ((P q j-P q i)^2)=∆^2*normTerm (rows U V P q) Aᵢ Bᵢ n := by
  rw [pow_two,Strait.convolve,normTerm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sub,map_sub]
  change (LineGuard.rowAt (P q) k j-LineGuard.rowAt (P q) k i)*
    (LineGuard.rowAt (P q) (n-k) j-LineGuard.rowAt (P q) (n-k) i)=_
  rw [h.relative (LineGuard.rowAt (P q) k),h.relative (LineGuard.rowAt (P q) (n-k))]
  unfold rows
  ring

lemma Site.read_metric (h : Site U V) (n : ℕ) :
    cf n (dist w c P i j)=∆^2*normSq (data U V a p w s c) (rows U V P) Aᵢ Bᵢ n := by
  simp only [dist,map_add,PowerSeries.coeff_C_mul,h.read_sq,normSq,data]
  ring

lemma Record.read_factor (g : Site U V) (r : Record U V a p w s c J P) (e : i≠j) (n : ℕ) :
    cf n (J i j)=(|∆|⁻¹)^3*factorAt (data U V a p w s c) (rows U V P) n Aᵢ Bᵢ := by
  have k : ∆≠0:=sub_ne_zero.mpr (g.separate.injective.ne (Ne.symm e))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [r.base,factorAt,mul_one]
    | succ n =>
      rw [LineGuard.gap_drive (r.inverse i j e) k (r.base_sq i j),factorAt,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [ih _ (by omega),g.read_metric (a:=a) (s:=s) (p:=p),mul_div_cancel_left₀ _ (pow_ne_zero 2 k)]
      ring

end LineBridge
