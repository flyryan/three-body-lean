module

public import ThreeBody.SpatialSymmetryQueriesPowers

/-! # Conflicting physical answers at one fixed first collision date -/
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

def Result (X : Trial s) (m n : ℕ) (b : ℝ) :=
  Parameters.signal X m=target m ∧
    Parameters.signal X n=b^n/b^m*target n

lemma broken_rescaled {J : Coeff} (ha : 0<a) (hl : 0<l) :
    Broken (rescaled a l J) ↔ Broken J := by
  have h (n : ℕ) : rescaled a l J n=0 ↔ J n=0 :=
    mul_eq_zero.trans (or_iff_right (show a*l^n≠0 by positivity))
  simp only [Broken,h]

lemma common (hi : Fits i m n) (hg : 0<G) (hs : 0<s) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ X : Trial s, At G X ∧ Result X m n b ∧
      (¬Reflects X ↔ Broken (record i)) := by
  obtain ⟨C,L,hc,hl,h₁,h₂⟩ := normalize hi
  have ht : Tendsto (fun b : ℝ => b*L) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuousAt_id.mul_const L).tendsto.mono_left
        (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact mul_pos hb hl
  filter_upwards [self_mem_nhdsWithin,ht.eventually (stretch hi.1 hi.2.1 hg hs)] with b hb hx
  change 0<b at hb
  have hq : 0<C/b^m := by positivity
  obtain ⟨X,hX,hJ⟩ := hx _ hq
  refine ⟨X,hX,⟨?_,?_⟩,?_⟩
  · rw [hJ,←h₁,rescaled,rescaled,mul_pow]
    field_simp
  · rw [hJ,←h₂,rescaled,rescaled,mul_pow]
    ring
  rw [broken hX.1.2.2.2.1,hJ,broken_rescaled hq (mul_pos hb hl)]

theorem obstruction (hg : 0<G) (hs : 0<s) (m n : ℕ) :
    ∃ X Y : Trial s, At G X ∧ At G Y ∧
      Parameters.signal X m=target m ∧ Parameters.signal Y m=target m ∧
      Parameters.signal X n=Parameters.signal Y n ∧ ¬Reflects X ∧ Reflects Y := by
  by_cases h : m%2=1 ∧ n%2=1
  · obtain ⟨X,Y,j⟩ := rivals hg hs h.1 h.2
    have he : target m=0 := by
      rw [target,ite_eq_right (by omega),ite_eq_left (Or.inl h.1)]
    exact ⟨X,Y,j.first,j.second,j.zero₁.trans he.symm,(j.all _ h.1).trans he.symm,
      j.zero₂.trans (j.all _ h.2).symm,j.different,j.symmetric⟩
  obtain ⟨i,j,hi,hj,ha,hb⟩ := points h
  obtain ⟨_,⟨X,hX,hx,h₁⟩,⟨Y,hY,hy,h₂⟩⟩ := ((common hi hg hs).and (common hj hg hs)).exists
  exact ⟨X,Y,hX,hY,hx.1,hy.1,hx.2.trans hy.2.symm,h₁.mpr ha,not_not.mp (mt h₂.mp hb)⟩

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
