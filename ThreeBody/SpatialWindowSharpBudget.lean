module

public import ThreeBody.SpatialWindowSharpThree
public import ThreeBody.SpatialWindowCases

/-! # Sharp sample counts for a finite list of motions -/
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


namespace Measurement
namespace Sharp

variable {ι : Type} {δ : ℝ}

/-- The dates may use the proposed motions and the scale of the window.
If the error bound is known, they may also use the noise bound. -/
def Schedule (p : ι → ℝ → ℝ) (t δ : ℝ) (informed : Bool) (k : ℕ) : Prop :=
  if informed then
    ∀ ε : ℝ, 0≤ε → ∃ s ⊆ Dates t δ, s.Finite ∧ s.ncard ≤ k ∧
      Enough (Dates t δ) s (fun _ => ε) p
  else
    ∃ s ⊆ Dates t δ, s.Finite ∧ s.ncard ≤ k ∧
      ∀ ε : ℝ, 0≤ε → Enough (Dates t δ) s (fun _ => ε) p

def Budget (informed : Bool) (k : ℕ) : Prop :=
  ∀ {ι : Type} [Finite ι] {t : ℝ} (xs : ι → Trial t), ∀ᶠ δ in 𝓝[>] (0:ℝ),
    (∀ s ∈ Dates t δ, ∀ i, s ∈ (xs i).life) ∧
      Schedule (fun i => (xs i).size) t δ informed k

lemma two_suffice : Budget true 2 := by
  intro ι _ t xs
  filter_upwards [at_most_two xs] with δ hδ
  refine ⟨hδ.1,?_⟩
  simp only [Schedule,ite_true]
  intro ε _
  rcases hδ.2 ε with h|h
  · exact ⟨_,h.1,finite_singleton _,by simp,h⟩
  refine ⟨_,h.1,?_,?_,h⟩
  · change ({t+δ,t-δ} : Set ℝ).Finite
    exact (finite_singleton _).insert _
  change ({t+δ,t-δ} : Set ℝ).ncard ≤ 2
  simpa using Set.ncard_insert_le (t+δ) {t-δ}

lemma three_suffice : Budget false 3 := by
  intro ι _ t xs
  let p := fun i => (xs i).size
  filter_upwards [finite_list xs] with δ hδ
  refine ⟨hδ.1,?_⟩
  simp only [Schedule,Bool.false_eq_true,ite_false]
  let s := ({t+δ,t-δ,t} : Set ℝ)
  have hs : Samples p t δ ⊆ s := by
    rintro _ (rfl|rfl|⟨rfl,_⟩) <;> simp [s]
  have hf : s.Finite := ((finite_singleton _).insert _).insert _
  have hk : s.ncard ≤ 3 := by
    have h₁ := Set.ncard_insert_le (t+δ) {t-δ,t}
    have h₂ := Set.ncard_insert_le (t-δ) {t}
    rw [Set.ncard_singleton] at h₂
    unfold s
    exact h₁.trans (by omega)
  exact ⟨_,(hδ.2 0).1,hf.subset hs,(ncard_le_ncard hs hf).trans hk,fun ε _ => hδ.2 ε⟩

lemma two_lower (hk : Budget true n) : 2≤n := by
  by_contra! hn
  obtain ⟨u,v,w,_,_,h⟩ := two_needed
  obtain ⟨δ,⟨_,hb,hf⟩,⟨_,hs⟩,hδ⟩ :=
    (h.and ((hk ![u,v,w]).and self_mem_nhdsWithin)).exists
  have hd : 0 < δ := hδ
  simp only [Schedule,ite_true] at hs
  obtain ⟨s,hsub,ht,hc,he⟩ := hs (4*δ) (by positivity)
  have hi : Identify s (fun _ => 4*δ) ![u.size,v.size,w.size] := by
    have hm : (fun i => (![u,v,w] i).size) = ![u.size,v.size,w.size] := by
      funext i;fin_cases i <;> rfl
    rw [hm] at he
    apply (he.same_tasks _).mp
    rw [← Identify, identify_iff]
    exact fun i j hij => identify_iff.mp hb i j (fun r hr => hij _ (ends_subset hd.le hr))
  have ha : ∃ r ∈ Dates 0 δ, s ⊆ {r} := by
    by_cases hw : s.Nonempty
    · obtain ⟨r,hr⟩ := hw
      exact ⟨r,hsub hr,fun _ hg => (Set.ncard_le_one_iff ht).mp (by omega) hg hr⟩
    exact ⟨0,center_mem hd.le,fun x hx => (hw ⟨x,hx⟩).elim⟩
  obtain ⟨r,hr,hg⟩ := ha
  apply hf r hr
  rw [identify_iff]
  exact fun i j hij => identify_iff.mp hi i j (fun a ha => hij _ (hg ha))

lemma three_lower (hk : Budget false n) : 3≤n := by
  obtain ⟨u,v,w,y,_,h⟩ := three_needed
  obtain ⟨δ,⟨_,hb⟩,⟨_,hs⟩,hδ⟩ :=
    (h.and ((hk (all_four u v w y)).and self_mem_nhdsWithin)).exists
  have hd : 0 < δ := hδ
  simp only [Schedule,Bool.false_eq_true,ite_false] at hs
  obtain ⟨s,hsub,ht,hc,he⟩ := hs
  have hf := (hb s hsub ht.isCompact).mp
    (fun ε hε ok => ((he ε hε).same_tasks ok).mp)
  have hh : (needed δ).ncard=3 := by
    have ne : -δ ∉ ({0,δ} : Set ℝ) := by
      simp only [mem_insert_iff,mem_singleton_iff,not_or];constructor <;> linarith
    have hz : (0:ℝ) ∉ ({δ} : Set ℝ) := hd.ne
    rw [needed,ncard_insert_of_notMem ne,ncard_insert_of_notMem hz,ncard_singleton]
  exact hh ▸ (ncard_le_ncard hf ht).trans hc

/-- Sharp worst-case count for a finite list. The short-window
threshold can depend on the list, independently of the accuracy. -/
theorem optimal :
    IsLeast {k | Budget true k} 2 ∧ IsLeast {k | Budget false k} 3 :=
  ⟨⟨two_suffice,fun _ hk => two_lower hk⟩,⟨three_suffice,fun _ hk => three_lower hk⟩⟩

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
