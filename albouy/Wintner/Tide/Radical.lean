module

public import Tide.Branch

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
variable (d : Route b z R)
include d

lemma scaled_square (k : Dom R f)
    (y : Scaled R c (p+p) (f*f) A) (i : A ≠ 0) :
    ∃ B, B^2=A ∧ Scaled R c p f B := by
  obtain ⟨a,j⟩ := k
  obtain ⟨_,_,t⟩ := d.feed j
  have u : ∀ᶠ x in 𝓝[>] (0:ℝ), ContinuousAt (Ray p (a c)) x := by
    filter_upwards [t c,self_mem_nhdsWithin] with x h (q:0<x)
    refine ContinuousAt.mul ?_ h.continuousAt
    exact Complex.continuous_ofReal.continuousAt.zpow₀ p
      (.inl (Complex.ofReal_ne_zero.mpr q.ne'))
  have r : Tendsto (fun x => Ray p (a c) x ^ 2) (𝓝[>] 0) (𝓝 A) := by
    have v := y.seen d (d.mul j j)
    unfold Leading at v
    apply v.congr'
    filter_upwards [self_mem_nhdsWithin] with x (q:0<x)
    simp only [Ray,Pi.mul_apply,zpow_add₀ (Complex.ofReal_ne_zero.mpr q.ne')]
    ring
  obtain ⟨B,s,m⟩ := square_limit u r i
  exact ⟨_,s,a,j,m⟩

lemma inverse_root (k : Dom R f) (e : g*f^2=1) (v : Scaled R c (-2*p) g A) (i : A≠0) :
    ∃ B, B≠0 ∧ A*B^2=1 ∧ Scaled R c p f B := by
  have h : Scaled R c (p+p) (f*f) A⁻¹ := v.lower d i (by
    rw [←sq,e,show -2*p+(p+p)=0 by omega,mul_inv_cancel₀ i]
    exact Scaled.one d) (d.times k k)
  obtain ⟨B,y,m⟩ := scaled_square d k h (inv_ne_zero i)
  have q : A*B^2=1 := by rw [y,mul_inv_cancel₀ i]
  exact ⟨_,fun h=>by simp [h] at q,q,m⟩

end Tide
