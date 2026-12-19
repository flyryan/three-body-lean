module

public import Tide.Tail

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
section Move
variable {r a₀ : ℝ} {q w h : ℝ→ℝ} {s : ps}
theorem pulse {i : Profile} (B : Badge i) (d : Trend q w h r a₀)
    (x : Head (fun t => q t/t) (pc r - px*pc a₀)) (l : Head h s)
    (j : First (denom i) s c) :
    ∀ {Q}, Read (fun t=>q t/t) Q → Pulse (denom i) (atₑ 1 Q) c := by
  intro Q read
  have m := d.head_vel l.full
  obtain ⟨p,P⟩ := Layer.exists_layer x
  obtain ⟨b,W⟩ := Layer.exists_layer m
  have eq := W.derive (Layer.shift l) d.vel (by simpa using (Layer.shift l).top.lim)
  have u : Count (denom i) (-(px*b)) c := by
    apply j.result
    · rw [eq]
      simp only [map_neg,Derivation.leibniz,PowerSeries.derivative_X,smul_eq_mul,
        PowerSeries.derivative_C,tick]
      ring
    simp
  have v : ∀ᶠ t in atTop,HasDerivAt (fun x => q x/x) ((w t-q t/t)/t) t := by
    filter_upwards [d.pos,eventually_gt_atTop 0] with t ht e
    convert ht.div (hasDerivAt_id' t) e.ne' using 1
    field_simp
  have θ := P.derive (W.sub P) v (by simpa using d.limit.1.sub d.approach)
  have k : Pulse (denom i) p c := by
    have κ := u.sub (B.silent (qX.mul (qC a₀)))
    rw [sub_zero] at κ
    have z : px*tick p= -(px*b)-px*pc a₀ := by
      simp only [map_sub,Derivation.leibniz,PowerSeries.derivative_X,PowerSeries.derivative_C,
        smul_eq_mul] at θ
      linear_combination px*θ
    exact show Count (denom i) (px*tick p) c by rwa [z]

  rwa [read.next P]
end Move

lemma Scaled.slide (d : Route b z R) (v : Scaled R 0 0 f A) {w : ℝ} (h : Pulse z f w)
    (c : ℝ) : Scaled R c 0 f (A+c*(w:ℂ)) := by
  obtain ⟨a,i,j⟩ := v
  refine ⟨a,i,?_⟩
  rw [Leading,ray_zero] at j ⊢
  apply (j.add_const _).congr'
  filter_upwards [d.swing i h c] with t u
  exact u.symm

lemma Level.initial (d : Route b z R) {r a t : ℝ} {Q W : bk}
    (k : atₑ 0 Q=pc r-px*pc a) (l : atₑ 0 W=pc t) :
    Level R c Q W 0 := by
  constructor <;> simp only [k,l,Nat.cast_zero,mul_zero,zero_add,show max ((0:ℤ)-3) 0=0 by decide,show max ((0:ℤ)-1) 0=0 by decide]
  · exact (Ready.cnst d _).sub d ((Ready.cnst d _).smul d (Ready.ind d))
  · exact Ready.cnst d _
  · rw [map_sub,Derivation.leibniz,PowerSeries.derivative_C,PowerSeries.derivative_C,
      PowerSeries.derivative_X,smul_eq_mul,smul_eq_mul,mul_zero,mul_one,zero_add,zero_sub]
    exact (Ready.cnst d _).neg d
  · rw [PowerSeries.derivative_C]
    exact Ready.zero d

end Tide
