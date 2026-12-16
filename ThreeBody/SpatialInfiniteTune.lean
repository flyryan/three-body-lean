module

public import ThreeBody.SpatialInfiniteCommon

/-! # Arbitrary contact size, ordinary slope, energy and nonzero spin -/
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
variable {x y d A w : E} {e ι : ℝ}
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
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)

namespace Continuum

variable {H₀ I₀ d₀ j₀ : ℝ}

lemma complete_scale (hs : ScaleFor i M R ℓ) (hz : i.z=0) (hy : i.y=0)
    (hv : i.p^2 < i.V) : Possible i := by
  have hr := hs.far
  have hl := hs.close
  have he := actual_balance M hl hr
  rw [Balanced,pressure_eq M hl hr] at he
  refine ⟨hs.weight ▸ mul_pos (outer_pos M) (pow_pos hr 2),
    hs.cusp ▸ mul_pos (inner_pos M) (pow_pos hl 2),?_,?_,?_,?_,?_,hv.le,?_⟩
  · rw [←hs.single]
    exact div_pos (mul_pos M.grav M.h₁) (pow_pos hr 3)
  · rw [←hs.single,←hs.full]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (show M.m₁<M.total by rw [Masses.total];linarith only [M.h₂,M.h₃]) M.grav)
      (pow_pos hr 3)
  · rw [←hs.weight,←hs.cusp,←hs.full,←hs.mix,←hs.single]
    exact he
  · rw [←hs.shift,←hs.mix,←hs.full,←hs.single]
    exact restriction M R hs.cube
  · norm_num [hz]
  simpa only [hz,hy,mul_zero,sub_zero,zero_pow (by decide : 2≠0),one_mul] using
    (sub_nonneg.mpr hv.le)

/-- Prescribe the size, its ordinary time derivative, the total
energy and the angular momentum magnitude. Equal masses are only
required for bodies 2 and 3. -/
theorem tune (M : Masses) (hm : M.m₂=M.m₃) (hi : 0<I₀) (hj : 0<j₀)
    (d₀ H₀ : ℝ) :
    ∃ i R ℓ, Family i M R ℓ ∧ i.I=I₀ ∧ 2*i.I*i.p=d₀ ∧
      energy i=H₀ ∧ angular i=(!₂[0,-j₀,0] : E) := by
  obtain ⟨ℓ,hl,hk⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M;positivity)
  let R := √(I₀/outerMass M)
  have hr : 0<R := Real.sqrt_pos.mpr (div_pos hi (outer_pos M))
  have hr' : outerMass M*R^2=I₀ := by
    rw [show R^2=I₀/outerMass M by exact Real.sq_sqrt (div_pos hi (outer_pos M)).le]
    exact mul_div_cancel₀ _ (outer_pos M).ne'
  let Λ := innerMass M*ℓ^2
  let g := M.G*M.total/R^3
  let p := d₀/(2*I₀)
  let V₀ := p^2+(j₀/I₀)^2
  let a := 9*(H₀-I₀*V₀/2+I₀*g)/(5*Λ)
  let i : Data := ⟨I₀,Λ,0,p,0,V₀,a,g,M.G*M.m₁/R^3,0,left M*right M*(ℓ/R)^2⟩
  have hs : ScaleFor i M R ℓ := by
    refine ⟨hr,hl,hr',rfl,rfl,rfl,hk,?_,rfl⟩
    change (left M-right M)*_=0
    simp only [left,right,hm,sub_self,zero_mul]
  have hv : i.p^2 < i.V := lt_add_of_pos_right _ (pow_pos (div_pos hj hi) 2)
  refine ⟨i,R,ℓ,⟨complete_scale hs rfl rfl hv,hs,rfl,rfl,hv⟩,rfl,?_,?_,?_⟩
  · exact mul_div_cancel₀ _ (mul_pos two_pos hi).ne'
  · have hΛ : 0<Λ := mul_pos (inner_pos M) (pow_pos hl _)
    change 5*Λ*a/9+I₀*V₀/2-I₀*g=H₀
    unfold a; field_simp;ring
  have hv' : lateral i=j₀/I₀ := by
    change √(p^2+(j₀/I₀)^2-p^2)=_
    rw [add_sub_cancel_left,Real.sqrt_sq (div_pos hj hi).le]
  rw [angular,hv',show i.I=I₀ from rfl,mul_div_cancel₀ _ hi.ne']

end Continuum
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
