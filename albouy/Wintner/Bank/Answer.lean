module

public import Bank.FourCase
public import Oar.Answer

@[expose] public section
noncomputable section
namespace Bank
open Set Filter Topology Polynomial

open Four hiding gap
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide hiding link
open Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
local notation "AX" => site m u x
local notation "AY" => site m u y
local notation "UX" => angle u x
local notation "UY" => angle u y
variable {τ : Equiv.Perm ι}
open Sill
variable {ρ β γ η : ℝ}
variable {E F₀ F₁ F₂ G₀ H₀ : ι→ps} {M : ι→ι→ps}
variable {n₀ n₁ : ℕ}
local notation "op" => Pier.D
local notation "R₀" => Pier.ray
variable {A₁ A₂ B₁ B₂ C₁ : ι→bk}
variable {P₀ B₀ : ι→bk} {j : ι}
variable {f₁ f₂ f₃ : ps} {ν₁ ν₂ : Profile→ℝ}
variable {r₀ : Profile→ps}
variable {r₁ r₂ : ℝ}
local notation "TY" => (Z+β • AY)

theorem symmetry {G : ℝ} (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (d : Independent (fun i=>G*m i) u) :
    Oar.Symmetry m I q v := by
  by_cases w : 4<Fintype.card ι
  · exact above w hG hm s e np d
  exact four (Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)) hG hm s e np d

/-- Wintner symmetry for every number of bodies above three on a separated
escape whose limiting velocities do not form a central configuration. -/
theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : 3 < Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (openness : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (changing : ¬Plane I q) (independent : Independent (fun i=>G*m i) u) :
    (∃ i j,i≠j ∧ m i=m j) ∧ Oar.Symmetry m I q v := by
  have s : Separate (fun i=>G*m i) I q v u :=
    ⟨Four.newton hG hm openness conn h dq dv,late,distinct,limit⟩
  have f := symmetry N hG hm s flat changing independent
  refine ⟨?_,f⟩
  obtain ⟨σ,⟨i,d⟩,_,r,_⟩ := f
  exact ⟨_,_,d,r i⟩

theorem mass_test {G : ℝ} (N : 3<Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i) :
    (∃ T q v u, Separate (fun i=>G*m i) (Ioi T) q v u ∧
      (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q ∧ Independent (fun i=>G*m i) u) ↔
    ∃ i j, i≠j ∧ m i=m j := by
  constructor
  · rintro ⟨T,q,v,u,s,f,h,w⟩
    obtain ⟨τ,⟨i,d⟩,_,b,_⟩ := symmetry N hG hm s ((eventually_gt_atTop T).mono f) h w
    exact ⟨τ i,i,d,b i⟩
  intro pairs
  obtain ⟨T,q,v,u,s,f,h,w⟩ := (Oar.mass_test N hG hm).mpr pairs
  exact ⟨T,q,v,u,s,f,h,w.independent⟩

end Bank
