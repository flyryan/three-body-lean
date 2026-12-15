module

public import ThreeBody.SpatialProfileIndices

/-! # Short observation windows without locating a pass first -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
variable {p : ℝ}

/-- The smallest binary separation in the next ten physical time units. -/
def low (f : ℝ → Triple3) (t : ℝ) : ℝ := sInf (lengthAt f '' Icc t (t+10))

lemma observed_le (f : ℝ → Triple3) (hs : s ∈ Icc t (t+10)) :
    low f t ≤ lengthAt f s := by
  refine csInf_le ?_ ⟨s,hs,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨u,_,rfl⟩
  exact norm_nonneg _

lemma observed_min (F : Sweep p k) (ht : 0 ≤ t) :
    ∃ s ∈ Icc t (t+10), lengthAt F.f s = low F.f t := by
  obtain ⟨s,hs,he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr
    (show t ≤ t+10 by linarith)) (show ContinuousOn (lengthAt F.f) (Icc t (t+10))
    from fun _ h => (F.trial.leg.length_cont (ht.trans h.1)).continuousWithinAt)
  refine ⟨s,hs,le_antisymm (le_csInf ⟨_,s,hs,rfl⟩ ?_) (observed_le _ hs)⟩
  rintro _ ⟨u,hu,rfl⟩
  exact he hu

lemma enclosing (F : Sweep p k) (n m : ℕ) (hn : F.date n ≤ t) (hm : t+10 ≤ F.date m) :
    ∃ i, F.date i ∈ Icc (F.date n) (F.date m) ∧ lengthAt F.f (F.date i) ≤ low F.f t := by
  have ht := (F.date_pos n).le.trans hn
  obtain ⟨u,hu,he⟩ := observed_min F ht
  obtain ⟨s,hs,hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr
    (show F.date n ≤ F.date m by linarith))
    (show ContinuousOn (lengthAt F.f) (Icc (F.date n) (F.date m))
      from fun _ h => (F.trial.leg.length_cont ((F.date_pos n).le.trans h.1)).continuousWithinAt)
  have hh : lengthAt F.f s ≤ low F.f t :=
    (hx (show u ∈ Icc (F.date n) (F.date m) from ⟨hn.trans hu.1,hu.2.trans hm⟩)).trans_eq he
  rcases hs.1.eq_or_lt with h₀|h₀
  · exact ⟨n,h₀.symm ▸ hs,by rwa [←h₀] at hh⟩
  rcases hs.2.eq_or_lt with h₁|h₁
  · exact ⟨m,h₁ ▸ hs,by rwa [h₁] at hh⟩
  have hl : IsLocalMin (lengthAt F.f) s :=
    (eventually_mem_set.mpr (Icc_mem_nhds h₀ h₁)).mono fun _ h => hx h
  obtain ⟨i,rfl⟩ := (F.all_dates ((F.date_pos n).trans h₀)).mp hl
  exact ⟨i,hs,hh⟩

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
