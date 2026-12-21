module

public import LineBridge.Distance

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label→ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {u b : Four.Row Label ℝ}
  {I : Set ℝ} {o : Label} {x y z : Tilt.V ℝ} {α β γ μ ν : ℝ} {σ : Equiv.Perm Label}
  {D η δ p t ρ ζ : ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))

open EqualStep LineJet

theorem transfer (hc : Central m I Q V₀ u b ν) (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (e : Alignment u b o x y z α β γ)
    (d : Units (m ∘ σ) (axis u o x ∘ σ) (axis b o y ∘ σ) U V D t ν η δ)
    (h : ρ*ζ*δ=1) (l : ζ≠0) (r : ρ≠0) :
    ∃ J P, Record U V (strength D ρ η) (t/δ) ((ρ*γ)^2) (β/ζ) ((ζ⁻¹)^2) J P := by
  let k:=clock ν α β t
  obtain ⟨A,f⟩:=hc.collect (σ 0) k
  obtain ⟨R,v⟩:=hc.radii (σ 0) k
  have plane:=f.plane (reading_flat flat hc.pos (σ 0) k) σ x y z
  refine ⟨reorder σ (red ρ (|D|^3) R),scaled σ D ζ ρ γ x y z A,
    scaled_table e d hc f v h,scaled_first e d hc v,scaled_inverse e d hc f v r l,?_⟩
  exact tri_scaled ρ D⁻¹ (D⁻¹*ζ) (D⁻¹/(ρ*γ)) _ _ _ σ plane

variable {q : ℝ}

theorem choice_impossible (hc : Central m I Q V₀ u b ν) (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (e : Alignment u b o x y z α β γ)
    (d : Choice (m ∘ σ) (axis u o x ∘ σ) (axis b o y ∘ σ) U V p q D t)
    (h : β=0 ∨ 4*β^2=1 ∨ 4*β^2=3) : False := by
  have c:=contraction hc.inward e
  rw [neg_neg] at c
  obtain ⟨η,δ,k⟩:=units d (c.permute σ)
  obtain ⟨ρ,ζ,j,l,r,w⟩:=clock_choice k h
  obtain ⟨J,P,f⟩:=transfer hc flat e k j l r
  exact exclude f (from_choice d) w (div_ne_zero (mul_ne_zero r k.ml.ne')
    (pow_ne_zero _ (abs_ne_zero.mpr k.d.ne'))) (sq_nonneg _) d.flat d.bound

end LineBridge
