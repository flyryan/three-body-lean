module

public import ThreeBody.SpatialInfiniteFamily

/-! # A common positive time for continuum many parameters -/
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

/-- An arbitrary positive lifetime for each real parameter still
allows an entire continuum of those parameters on a common short
interval. This argument needs no continuity in the parameter. -/
theorem common_time {a b : ℝ} (hab : a<b) {P : ℝ → ℝ → Prop}
    (h : ∀ r ∈ Ioo a b, ∀ᶠ s in 𝓝[>] (0:ℝ), P r s) :
    ∃ f : ℝ → ℝ, Function.Injective f ∧ (∀ r, f r∈Ioo a b) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r, P (f r) s := by
  have he : Cardinal.mk ↥(Ioo a b)=Cardinal.mk (ℕ → ℝ) := by
    rw [Cardinal.mk_Ioo_real hab,←Cardinal.power_def,Cardinal.mk_real,
      Cardinal.mk_nat,Cardinal.continuum_power_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  let covers (n : ℕ) (x : Ioo a b) := ∀ s∈Ioo (0:ℝ) (1/((n:ℝ)+1)), P x s
  have hc (x : Ioo a b) : ∃ n, covers n x := by
    obtain ⟨d,hd,hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h x x.property)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
    exact ⟨n,fun _ hs => hw ⟨hs.1,hs.2.trans hn⟩⟩
  have hs : ∃ n, ∀ r : ℝ, ∃ x, covers n x ∧ e x n=r := by
    by_contra! hh
    choose missing hmiss using hh
    obtain ⟨n,hn⟩ := hc (e.symm missing)
    exact hmiss n (e.symm missing) hn (by rw [e.apply_symm_apply])
  obtain ⟨n,hn⟩ := hs
  choose pick hp hq using hn
  refine ⟨fun r => (pick r).val,?_,fun r => (pick r).property,?_⟩
  · intro x y hxy
    have hh : pick x=pick y := Subtype.ext hxy
    exact (hq x).symm.trans (hh.symm ▸ hq y)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 1/((n:ℝ)+1) by positivity)] with s ht
  exact fun r => hp r s ht

end Continuum
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
