module

public import LineBasis.Flip

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

open Strait Tilt Horizon LinePencil Set Filter
variable {I : Set ℝ} {Q V : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ : ℝ}

lemma portrait_family (hc : Central m I Q V U B ν) (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (fr : Oblique U B x y z σ α β γ u v)
    (eq : ∀ i,axis B 0 y i=p*sites u v i+shape δ t i) :
    Family (LineGuard.mass m) u v (rate m ν σ) (σ*LineGuard.factor m/|σ|^3)
        β δ t p (σ*γ) := by
  have nd : δ≠0 ∨ t≠0 := by
    by_contra! n
    exact fr.depth ⟨p,fun i=>by rw [eq,n.1,n.2];fin_cases i <;> simp [shape]⟩
  refine ⟨div_ne_zero (mul_ne_zero fr.ne (scale_pos (hc.run.mass 0)).ne')
    (pow_ne_zero _ (abs_ne_zero.mpr fr.ne)),fr.sign,nd,mul_ne_zero fr.ne fr.positive.ne',?_⟩
  intro a b
  have Y : Portrait (axis B 0 y) u v a⁻¹ (a*p) (a*δ) (a*t) := by
    refine ⟨inv_ne_zero b,fun i=>?_⟩
    rw [eq]
    rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
      simp only [shape,Matrix.cons_val] <;> field_simp <;> ring
  have A:=fr.script hc flat Y
  rw [show a*(σ*LineGuard.factor m/|σ|^3)=σ/a⁻¹*LineGuard.factor m/|σ|^3 by
    rw [div_inv_eq_mul];ring,
    show a*(σ*γ)=σ/a⁻¹*γ by rw [div_inv_eq_mul];ring]
  exact A

def flowProfile (m : Label→ℝ) (σ β δ t p γ : ℝ) : Profile :=
  profile (σ*LineGuard.factor m/|σ|^3) β δ t p (σ*γ)

def Tested (m : Label→ℝ) (u v : ℝ) (B₀ : Finset Profile) : Prop :=
  ∀ {I Q V U B ν x y z σ α β γ p δ t},
    Central m I Q V U B ν → (∀ᶠ r in atTop, leanOn (Q r)) →
    Oblique U B x y z σ α β γ u v → 4*β^2=1 →
    (∀ i,axis B 0 y i=p*sites u v i+shape δ t i) →
    δ≠0 ∧ flowProfile m σ β δ t p γ∈B₀

lemma unique_rate {l' : ℝ} (h : Balanced m u v l) (h' : Balanced m u v l') :
    l=l' := by
  have x:=(h 1).symm.trans (h' 1)
  rw [show sites u v 1=2 by rfl] at x
  linarith

/-- With fixed mass order and fixed gap ratios of the limiting velocities,
the half-shear case permits at most eight normalized profiles in a turning
plane. The proof gives a necessary list, not existence of any one entry. -/
theorem physical (s : 2<u) (r : u<v) (d : 2≤v-u)
    (k : ∀ i,0<m i) (n : ¬LineCensus.PairedOrder m) :
    ∃ B₀ : Finset Profile,B₀.card≤8 ∧ Tested m u v B₀ := by
  by_cases gh : ∃ l,Balanced (LineGuard.mass m) u v l
  · obtain ⟨l,h⟩:=gh
    obtain ⟨B₀,i,f⟩:=eight s r (scaled_pos k) h
    refine ⟨B₀,i,?_⟩
    intro I Q V U B ν x y z σ α β γ p δ t hc flat fr e eq
    have y₀:=fr.eq hc.inward
    have a:=portrait_family hc flat fr eq
    have j:=unit_spoke s r (scaled_pos k 3) y₀ a e
    have v₀:=outside s r d n hc flat fr e j eq (first_mode a y₀ e j)
    rw [unique_rate y₀ h] at a
    exact f _ _ _ _ _ _ a e v₀
  refine ⟨∅,by simp,?_⟩
  intro I Q V U B ν x y z σ α β γ p δ t hc flat fr
  exact False.elim (gh ⟨_,fr.eq hc.inward⟩)

end LineBasis
