module

public import ThreeBody.SpaceFlyoutFive
public import ThreeBody.SpaceFlyoutContactRead

/-! # The physical observation with five polynomial signs -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- W denotes the pair mass times the derivative of the outer Jacobi
vector. At a BC contact only this surviving velocity is needed. -/
def Test (M : Masses) (e : ℝ) (P : Triple3) (W : E) :=
  Five M.m₁ (M.m₂+M.m₃) M.total (Detection.gravity M) e (Ejection.weight M)
    ⟪pair P,pair P⟫ ⟪Detection.observer M P,Detection.observer M P⟫ ⟪Detection.observer M P,W⟫

def Trial (M : Masses) (e : ℝ) (P Z : Triple3) := Test M e P (Detection.observer M Z)

lemma test_iff (M : Masses) (e : ℝ) (P : Triple3) (w : E) :
    Test M e P ((M.m₂+M.m₃) • w) ↔
      Reading M e (innerRadius P) (outerRadius M P) (Early.outward (Flyout.offset M P) w) := by
  rw [Test,Detection.outer_square,Ejection.radial_dot,real_inner_self_eq_norm_sq]
  exact five_iff M e (norm_nonneg _) (norm_nonneg _)

lemma test_signal (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :
    Test M e (f t) ((M.m₂+M.m₃) • deriv (jacobi M f) t) ↔ Signal M e f t :=
  test_iff M e _ _

theorem trial_signal (H : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    Trial M e (f t) (deriv f t) ↔ Signal M e f t := by
  have hh : deriv (jacobi M f) t = Flyout.offset M (deriv f t) :=
    (Flyout.offset_deriv M (H.regular ho).2.1.hasDerivAt).deriv
  rw [←test_signal,hh,Trial,Detection.observer_eq]

theorem trial_iff (H : Journey M e D f) :
    Outcome D f ↔ ∃ t ∈ D, Sundman.ordinary (f t) ∧ Trial M e (f t) (deriv f t) := by
  constructor
  · intro i
    obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventual_iff H).mp i)
    have ho := (H.laws _ (hT T le_rfl).1).isolated
    have hsub : Ioi T ⊆ ({T} : Set ℝ)ᶜ := fun _ ht => ne_of_gt ht
    obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and
      (ho.filter_mono (nhdsWithin_mono T hsub))).exists
    obtain ⟨hd,hi⟩ := hT t (le_of_lt ht)
    exact ⟨t,hd,ht',(trial_signal (H.laws t hd) ht').mpr hi⟩
  rintro ⟨t,ht,ho,hi⟩
  exact ((trial_signal (H.laws t ht) ho).mp hi).outcome H ht

end BoundedPair
end Tidal

end ThreeBody.Space
