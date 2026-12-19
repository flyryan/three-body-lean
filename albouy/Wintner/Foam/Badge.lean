module

public import Foam.Simple

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
variable {i j : Profile} {a b f g w : ps}
local notation "χ" => (algebraMap ℝ ℂ)

abbrev BranchOK (i : Profile) := Branch i (denom i) (invr i)

structure Badge (i : Profile) : Prop where
  mix : mixed i
  valid : BranchOK i

lemma nz (v : BranchOK i) : denom i≠0 := by
  intro n
  have e := v.inverse
  rw [n,zero_mul] at e; exact zero_ne_one e

lemma square (v : BranchOK i) : denom i*denom i=(curve i : ps) := by
  rw [curve_series,←v.square,pow_two]

lemma denominator (v : BranchOK i) : Atom (denom i) := by
  rw [Atom,square v]; exact qpoly _

lemma reciprocal (v : BranchOK i) : Atom (invr i) := by
  apply (denominator v).self.pull (mul_ne_zero (nz v) (nz v))
  rw [mul_mul_mul_comm,v.inverse,mul_one]
  exact qone

lemma Badge.irrational (h : Badge i) : ¬QuotientGerm (denom i) := by
  rintro ⟨p,q,d,e⟩
  obtain ⟨z,n,k⟩ := complex_root h.mix
  have u : q≠0 := by
    intro a
    rw [a,coe_zero] at e
    exact (mul_ne_zero (poly_ne d) (nz h.valid)) e
  apply odd_root h.mix d (r:=1) one_ne_zero n k u (by rw [map_one];exact one_ne_zero)
  apply Polynomial.coe_injective ℝ
  rw [coe_mul,coe_mul,coe_mul,coe_mul,coe_one,←square h.valid,←e]
  ring

lemma Badge.separate (h : Badge i) (t : BranchOK j) (d : j ≠ i) :
    ¬component (denom i) (invr j) := by
  rintro ⟨p,q,m,e⟩
  have u : (p:ps)*denom i=(q:ps)*denom j := by
    rw [←e,mul_assoc,mul_assoc,mul_comm (invr j),t.inverse,mul_one]
  obtain ⟨z,n,k⟩ := complex_root h.mix
  have a : q≠0 := by
    intro r
    rw [r,coe_zero,zero_mul] at u
    exact (mul_ne_zero (poly_ne m) (nz h.valid)) u
  have v : curve j≠0 := by
    intro l
    have w := square t
    rw [l,coe_zero] at w
    exact mul_ne_zero (nz t) (nz t) w
  apply odd_root h.mix m v n k a (fun y => d (curve_unique n y k))
  apply Polynomial.coe_injective ℝ
  rw [coe_mul,coe_mul,coe_mul,coe_mul,←square h.valid,←square t,
    mul_mul_mul_comm,mul_mul_mul_comm (q:ps) (q:ps),u]

lemma Badge.omitQ (h : Badge i) (x : QuotientGerm f) : Mark (denom i) f 0 := by
  by_cases e : f=0
  · subst f;exact Mark.zero _
  apply Mark.none x.atom
  intro b
  exact h.irrational (x.pull e (by rw [mul_comm];exact b))

lemma Badge.read (h : Badge i) (t : BranchOK j) :
    Mark (denom i) (invr j) (if j=i then invr j else 0) := by
  split
  · subst j
    apply Mark.all
    rw [component,h.valid.inverse]
    exact qone
  rename_i d
  exact Mark.none (reciprocal t) (h.separate t d)

end Foam
