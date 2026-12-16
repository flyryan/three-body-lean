module

public import ThreeBody.SpatialLiftConditions

/-! # Realizing a prescribed scale and gravity constant -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}

/-- A choice of physical units for the mass and length data. -/
structure ScaleFor (i : Data) (M : Masses) (R ℓ : ℝ) : Prop where
  far : 0 < R
  close : 0 < ℓ
  weight : outerMass M*R^2=i.I
  cusp : innerMass M*ℓ^2=i.Λ
  full : M.G*M.total/R^3=i.g
  single : M.G*M.m₁/R^3=i.h
  cube : ℓ^3=9*gm M/2
  shift : (left M-right M)*(ℓ/R)=i.w
  mix : left M*right M*(ℓ/R)^2=i.r

lemma Possible.radius (hi : Possible i) (hG : 0 < G) :
    ∃ R : ℝ, 0<R ∧ R^5=i.I*G*i.g/(i.h*(i.g-i.h)) := by
  have hh := hi.single
  have hg := hh.trans hi.apart
  have hd := sub_pos.mpr hi.apart
  have hs := hi.size
  have h : 0 < i.I*G*i.g/(i.h*(i.g-i.h)) := by positivity
  exact ⟨_ ,Real.rpow_pos_of_pos h ((5:ℝ)⁻¹),Real.rpow_inv_natCast_pow h.le
    (by decide : (5:ℕ)≠0)⟩

/-- The remaining freedom in the radius is removed by prescribing
any positive gravity constant. -/
theorem Possible.masses (hi : Possible i) (hG : 0 < G) :
    ∃ (M : Masses) (R ℓ : ℝ), M.G=G ∧ ScaleFor i M R ℓ := by
  obtain ⟨R,hR,h₅⟩ := hi.radius hG
  obtain ⟨b,c,k,hb,hc,hk,hbc,h₃,hw,hm⟩ := hi.split
  let u := R^3/G
  have hu : 0 < u := by unfold u; positivity
  have hd := sub_pos.mpr hi.apart
  have hh := hi.single
  have hg := hh.trans hi.apart
  let M : Masses := ⟨i.h*u,b*((i.g-i.h)*u),c*((i.g-i.h)*u),G,by positivity,
    by positivity,by positivity,hG⟩
  have hp : M.m₂+M.m₃=(i.g-i.h)*u := by
    change b*_+c*_=_
    rw [←add_mul,hbc,one_mul]
  have ht : M.total=i.g*u := by
    rw [Masses.total,add_assoc,hp]
    change i.h*u+_=_
    ring
  have h₁ : left M=b := by
    rw [left,hp]
    exact mul_div_cancel_right₀ _ (mul_pos hd hu).ne'
  have h₂ : right M=c := by
    rw [right,hp]
    exact mul_div_cancel_right₀ _ (mul_pos hd hu).ne'
  have hn : outerMass M*R^2=i.I := by
    rw [outerMass,hp,ht]
    change i.h*u*((i.g-i.h)*u)/(i.g*u)*R^2=_
    unfold u
    field_simp
    field_simp at h₅
    linarith only [h₅]
  have hm₁ : M.G*M.m₁/R^3=i.h := by
    change G*(i.h*u)/R^3=_
    unfold u
    field_simp
  have hf : M.G*M.total/R^3=i.g := by
    rw [ht]
    change G*(i.g*u)/R^3=_
    unfold u
    field_simp
  have hℓ := mul_pos hk hR
  have hr : k*R/R=k := mul_div_cancel_right₀ _ hR.ne'
  refine ⟨M,R,k*R,rfl,hR,hℓ,hn,?_,hf,hm₁,?_,by rw [hr,h₁,h₂,hw],by rw [hr,h₁,h₂,hm]⟩
  · have h := actual_balance M hℓ hR
    rw [Balanced,hn,pressure_eq _ hℓ hR,hm₁,Constants.mix] at h
    simp only [constants,hf,h₁,h₂,hr,hm] at h
    exact mul_right_cancel₀ hh.ne' (h.symm.trans hi.balance)
  rw [mul_pow,h₃,gm,hp]
  change _=9*(G*_)/2
  unfold u
  field_simp

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
