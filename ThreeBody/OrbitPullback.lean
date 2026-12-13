module

public import ThreeBody.OrbitBounds

/-! # Newtonian branches on a common gap clock, including both endpoints -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

open Oblique
def observed (D : ReleaseData E M) (C v σ : ℝ → ℝ) : Binary.Branch where
  u := D.track.u ∘ σ
  H := D.track.H ∘ σ
  C := C ∘ σ
  S := D.track.S ∘ σ
  r := D.rOut ∘ σ
  v := v ∘ σ
  j := D.track.j ∘ σ
  f := D.track.f ∘ σ
  g := D.track.g ∘ σ
  W := D.W ∘ σ

namespace Regular
variable {U : Set Chart.Point} {D : ReleaseData E M} {C v₀ σ ρ : ℝ → ℝ}
    (N : Regular D k U C v₀)
include N

theorem pullback {P : Track} (R : Sync P D.track σ)
    (hr : ∀ t ∈ Ioo 0 P.T, HasDerivAt σ (ρ t) t) (he : D.ε = P.ε) :
    Binary.Path (observed D C v₀ σ) P.a ρ P.T P.ε (strength M) (allowance M k) := by
  obtain ⟨hi,hj⟩ := R.maps N.time
  refine ⟨N.uc.comp (R.cont.mono Ico_subset_Icc_self) hi,N.closedH.comp R.cont hj,
    N.closedC.comp R.cont hj,D.rOut_cont.comp R.cont hj,N.closedV.comp R.cont hj,
    ?_,?_,?_,?_,?_,fun t ht => N.inward _ (R.inside t ht),?_,?_,
    fun t ht => N.bounds (R.inside t ht),?_,?_,?_,?_,?_⟩
  · exact (congrArg D.track.u R.zero).trans N.rest
  · exact (congrArg D.track.H R.zero).trans N.zero
  · exact (congrArg D.track.H R.last).trans N.terminal
  · exact (congrArg D.rOut R.zero).trans D.initial
  · exact (congrArg v₀ R.zero).trans N.startV
  · intro t ht
    rw [← R.same t (Ioo_subset_Icc_self ht)]
    exact N.lower _ (R.inside t ht)
  · intro t ht
    rw [← R.same t (Ioo_subset_Icc_self ht),← he]
    exact N.spinBound (R.inside t ht)
  · intro t ht
    rw [← R.same t (Ioo_subset_Icc_self ht),← he]
    exact (N.du _ (R.inside t ht)).comp t (hr _ ht)
  · intro t ht
    rw [← R.same t (Ioo_subset_Icc_self ht),← he]
    exact (N.dH _ (R.inside t ht)).comp t (hr _ ht)
  · intro t ht
    rw [← R.same t (Ioo_subset_Icc_self ht)]
    exact (N.dAngle (R.inside t ht)).comp t (hr _ ht)
  · intro t ht
    have hh := Ioo_subset_Ico_self (R.inside t ht)
    change HasDerivAt (D.rOut ∘ σ) (v₀ (σ t) * ρ t) t
    rw [N.velEq hh]
    exact (D.drOut hh).comp t (hr _ ht)
  intro t ht
  rw [← he]
  exact (N.dVel (R.inside t ht)).comp t (hr _ ht)

end Regular

end Far

end ThreeBody.Release
