module

public import ThreeBody.SpatialSymmetryQueriesEscape

/-! # Two positive factors interpolate any two prescribed scales -/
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


namespace SymmetryQueries
open OddTest
variable {j : Data} {X : Trial t} {m : ℕ} {l : ℝ}

lemma power (ha : 0<a) (hb : 0<b) (hm : m<n) :
    ∃ C L : ℝ, 0<C ∧ 0<L ∧ C*L^m=a ∧ C*L^n=b := by
  let L := (b/a)^((1:ℝ)/((n-m:ℕ):ℝ))
  have hp : 0<b/a := div_pos hb ha
  have hl : 0<L := Real.rpow_pos_of_pos hp _
  have he : L^(n-m)=b/a := by
    have h₀ : ((n-m:ℕ):ℝ)≠0 := by exact_mod_cast (show n-m≠0 by omega)
    rw [show L=(b/a)^((1:ℝ)/((n-m:ℕ):ℝ)) from rfl,←Real.rpow_mul_natCast hp.le,
      div_mul_cancel₀ _ h₀,Real.rpow_one]
  refine ⟨a/L^m,L,by positivity,hl,div_mul_cancel₀ _ (by positivity),?_⟩
  rw [show L^n=L^m*L^(n-m) by rw [←pow_add,Nat.add_sub_of_le hm.le],←mul_assoc,
    div_mul_cancel₀ _ (by positivity),he,mul_div_cancel₀ _ ha.ne']

lemma normalize (h : Fits i m n) :
    ∃ C L : ℝ, 0<C ∧ 0<L ∧ rescaled C L (record i) m=target m ∧
      rescaled C L (record i) n=target n := by
  obtain ⟨_,_,⟨a,ha,hm⟩,⟨b,hb,hn⟩⟩ := h
  rcases lt_trichotomy m n with h|h|h
  · obtain ⟨C,L,hc,hl,h₁,h₂⟩ := power ha hb h
    exact ⟨C,L,hc,hl,by rw [rescaled,h₁,hm],by rw [rescaled,h₂,hn]⟩
  · subst n
    exact ⟨a,1,ha,one_pos,by simpa [rescaled] using hm,by simpa [rescaled] using hm⟩
  obtain ⟨C,L,hc,hl,h₂,h₁⟩ := power hb ha h
  exact ⟨C,L,hc,hl,by rw [rescaled,h₁,hm],by rw [rescaled,h₂,hn]⟩

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
