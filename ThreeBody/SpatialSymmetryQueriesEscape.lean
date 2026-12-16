module

public import ThreeBody.SpatialSymmetryQueriesReady

/-! # Zeroing any prescribed odd coefficient along a nonsymmetric path -/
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

variable {x₀ : ℝ}

/-- There is a broken-symmetry record on this arc for which any one
prescribed odd coefficient agrees exactly with the central record. -/
lemma avoid (hx : 0<x₀) (hs : x₀≤1) (hn : n%2=1) :
    ∃ a b : ℝ, Near x₀ a b ∧ ¬(a=0 ∧ b=0) ∧ record (patch x₀ a b) n=0 := by
  let r := x₀/4
  have hr : 0<r := by unfold r; positivity
  have he : -r≤r := by linarith
  let f := fun u : ℝ => value n (x₀,u,r-|u|)
  have hf : ContinuousOn f (Icc (-r) r) :=
    ((continuous n).comp (show Continuous (fun u : ℝ => (x₀,u,r-|u|)) by fun_prop)).continuousOn
  have ht : f (-r)= -f r := by
    have hi := (along hx hs (show r∈Icc (-r) r from ⟨he,le_rfl⟩)).1.valid
    change record (patch x₀ (-r) (r-|-r|)) n= -record (patch x₀ r (r-|r|)) n
    rw [←odd hi hn]
    simp [opposite,patch,abs_of_pos hr,←show r=x₀/4 from rfl]
  have h : 0 ∈ f '' Icc (-r) r := by
    rcases le_total 0 (f r) with ha | ha
    · exact intermediate_value_Icc he hf ⟨by linarith only [ht,ha],ha⟩
    exact intermediate_value_Icc' he hf ⟨ha,by linarith only [ht,ha]⟩
  obtain ⟨z,hz,hf⟩ := h
  obtain ⟨h₁,h₂⟩ := along hx hs hz
  exact ⟨_,_,h₁,h₂,hf⟩

def Fits (i : Data) (m n : ℕ) :=
  Possible i ∧ i.p^2 < i.V ∧
    (∃ a : ℝ, 0<a ∧ a*record i m=target m) ∧
    (∃ b : ℝ, 0<b ∧ b*record i n=target n)

theorem points (h : ¬(m%2=1 ∧ n%2=1)) :
    ∃ i j : Data, Fits i m n ∧ Fits j m n ∧ Broken (record i) ∧ ¬Broken (record j) := by
  obtain ⟨x,⟨hx,hs⟩,hm,hn⟩ :=
    ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).and
      ((ready m).and (ready n))).exists
  let k := if m%2=1 then m else if n%2=1 then n else 1
  have hk : k%2=1 := by unfold k;split_ifs <;> omega
  obtain ⟨a,b,hv,hd,h₀⟩ := avoid hx hs.le hk
  have ha : m%2=1 → record (patch x a b) m=0 := by
    intro hp
    rwa [show m=k by simp [k,hp]]
  have hb : n%2=1 → record (patch x a b) n=0 := by
    intro hp
    rwa [show n=k by simp [k,hp,show m%2≠1 by tauto]]
  have hc := center hx hs.le
  refine ⟨_,_,⟨hv.valid,hv.active,hm _ _ hv ha,hn _ _ hv hb⟩,
    ⟨hc.valid,hc.active,hm _ _ hc (symm hc),hn _ _ hc (symm hc)⟩,hv.different hd,?_⟩
  exact not_not.mpr ⟨symm hc (by decide),symm hc (by decide),symm hc (by decide)⟩

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
