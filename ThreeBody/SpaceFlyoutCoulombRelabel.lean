module

public import ThreeBody.SpaceFlyoutCoulombRecurrent
public import ThreeBody.SpatialAxisSymmetry

/-! # Matching centered flights at any ordinary instant, in either time direction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Flyout (left right)
variable {j : ℝ → Triple3} {Z : Triple3}

theorem relative_identical (H : Flight M e D f) (K : Flight M e D j)
    (ht : t ∈ D) (ho : Sundman.ordinary (f t))
    (h₀ : centered M (f t) = centered M (j t))
    (h₁ : centered M (deriv f t) = centered M (deriv j t)) :
    EqOn (Space.offset M f) (Space.offset M j) D := by
  obtain ⟨z,hz,_,hZ,hv⟩ := H.relative.represented
  obtain ⟨w,hw,_,hW,hu⟩ := K.relative.represented
  have ha := (offset_ordinary M f t).mpr ho
  change Space.offset M f t = Space.offset M j t at h₀
  have hb : Sundman.ordinary (Space.offset M j t) := h₀ ▸ ha
  have hi : Sundman.ordinary (record M e z 0 t) := by
    rw [record,sub_zero,(hZ t ht).eq_of_nhds]
    exact ha
  have he : record M e z 0 = record M e w 0 := by
    apply hz.coincide hw hi
    · rw [record,record,sub_zero,(hZ t ht).eq_of_nhds,(hW t ht).eq_of_nhds,h₀]
    rw [rates,rates,sub_zero,hv _ ht ha,hu _ ht hb]
    exact h₁
  intro u hu
  have hh := congrFun he u
  rwa [record,record,sub_zero,(hZ u hu).eq_of_nhds,(hW u hu).eq_of_nhds] at hh

theorem relative_local (H : Flight M e D f) (K : Flight M e D j)
    (ht : t ∈ D) (h : Space.offset M f =ᶠ[𝓝 t] Space.offset M j) :
    EqOn (Space.offset M f) (Space.offset M j) D := by
  obtain ⟨z,hz,_,hZ,_⟩ := H.relative.represented
  obtain ⟨w,hw,_,hW,_⟩ := K.relative.represented
  have hr (z : ℝ → Phase) : record M e z 0 = Space.orbit M e z := by funext u; rw [record,sub_zero]
  have h₀ := hZ t ht
  have h₁ := (hW t ht).trans h.symm
  rw [←hr] at h₀ h₁
  have hh := hz.common hw (H.relative.law t ht) h₀ h₁
  rw [hr,hr] at hh
  intro u hu
  exact (hZ u hu).eq_of_nhds.symm.trans (hh.symm ▸ (hW u hu).eq_of_nhds)

lemma centered_match :
    centered M Q = centered M V ↔
    pair Q = pair V ∧ Flyout.offset M Q = Flyout.offset M V := by
  constructor
  · intro h
    have h₁ : pair Q = pair V :=
      (centered_edges M Q).2.1.symm.trans ((congrArg rightGap h).trans (centered_edges M V).2.1)
    have h₂ : Q.1-Q.2.1 = V.1-V.2.1 := by
      rw [←neg_sub Q.2.1,←neg_sub V.2.1]
      exact congrArg Neg.neg ((centered_edges M Q).1.symm.trans
        ((congrArg leftGap h).trans (centered_edges M V).1))
    exact ⟨h₁,by rw [Flyout.offset,Flyout.offset,h₁,h₂]⟩
  rintro ⟨hp,hy⟩
  rw [←anchor M Q,←anchor M V,←neg_sub Q.1,←neg_sub V.1,
    Flyout.first M Q,Flyout.first M V,Flyout.second M Q,Flyout.second M V,hp,hy]

end Tidal.LongRange

end ThreeBody.Space
