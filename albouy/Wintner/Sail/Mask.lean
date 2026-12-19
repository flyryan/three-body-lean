module

public import Sail.Spectrum

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

def signature (a b₁ c d r s : ℝ) : Profile :=
  (-((a*r+b₁*s)*r+(c*r+d*s)*s)/(r^2+s^2),((a*r+b₁*s)^2+(c*r+d*s)^2)/(r^2+s^2))

lemma signature_scale (a b₁ c d r s t : ℝ) (w : t≠0) :
    signature a b₁ c d (t*r) (t*s)=signature a b₁ c d r s := by
  have l (v f : ℝ) : t^2*v/(t^2*f)=v/f := mul_div_mul_left v f (pow_ne_zero 2 w)
  unfold signature
  rw [show (t*r)^2+(t*s)^2=t^2*(r^2+s^2) by ring]
  congr 1
  · refine Eq.trans ?_ (l _ _)
    congr 1
    ring
  refine Eq.trans ?_ (l _ _)
  congr 1
  ring

def mask (a b₁ c d p q : ℝ) (g : Profile) :=
  fun r s=>if signature a b₁ c d r s=g then p*r+q*s else 0

lemma mask_along (a b₁ c d p q : ℝ) (g : Profile) : along (mask a b₁ c d p q g) := by
  intro t r s
  by_cases h : t=0
  · simp [h,mask]
  simp only [mask,signature_scale _ _ _ _ _ _ _ h]
  split <;> ring

namespace Pitch
variable (p : Pitch m u L x y z a b₁ c d)
include p

lemma classify (i j : ι) : tag m u i j=
    signature a b₁ c d (angle u x j-angle u x i) (angle u y j-angle u y i) := by
  obtain ⟨r,s,q⟩ := p.norms i j
  rw [tag,profile,r,s,q,signature]

lemma rest {g : Profile} (w : ¬mixed g) (f : resolves m u L x) (h : resolves m u L y)
    (j : Comb (angle u x) (angle u y) Z r s) : L.Holds (rows m u g Z) := by
  have h₁ := other (p.hX.both p.hY p.first) f
  have h₂ := other (p.hX.both p.hY p.second) h
  obtain ⟨_,_,_,v,π⟩ := p.radial
  obtain ⟨α,β,k⟩ := interpolate v (mask_along a b₁ c d r s g)
  apply h₁.both h₂ (p:=α) (r:=β)
  have e (i : ι) : rows m u g Z i =
      α*actOn m u (straightBin m u) (angle u x) i+
      β*actOn m u (straightBin m u) (angle u y) i := by
    simp only [rows,actOn,sliceSum,mul_sum,←sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases f : straightBin m u i l
    · have u₁ := k _ _ (π i l f)
      rw [mask,←p.classify] at u₁
      simp only [ite_eq_left f,oneBin,interaction,j l i]
      split
      next d => rw [ite_eq_left d] at u₁;linear_combination m l*(len (u l-u i))⁻¹^3*u₁
      next d => rw [ite_eq_right d] at u₁;linear_combination m l*(len (u l-u i))⁻¹^3*u₁
    have n : ¬oneBin m u g i l := fun eq=>f (show ¬mixed (tag m u i l) by rw [show tag m u i l=g from eq];exact w)
    rw [ite_eq_right n,ite_eq_right f,ite_eq_right f]
    ring
  intro i l
  rw [e,e]
  ring

end Pitch

end Sail
