module

public import ThreeBody.OrbitNeighborhood

/-! # Endpoint data and estimates for a physical binary release -/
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
def allowance (M : Masses) (k : ℝ) :=
  max (max (max k (k*durationCap M)) (max (cap M) (durationCap M)))
    (fallCap (cap M) (durationCap M))

lemma allowances (M : Masses) (k : ℝ) :
    k ≤ allowance M k ∧ k * durationCap M ≤ allowance M k ∧ cap M ≤ allowance M k ∧
    durationCap M ≤ allowance M k ∧ fallCap (cap M) (durationCap M) ≤ allowance M k := by
  have h : allowance M k ≤ allowance M k := le_rfl
  change max (max (max k (k*durationCap M)) (max (cap M) (durationCap M)))
    (fallCap (cap M) (durationCap M)) ≤ allowance M k at h
  simp only [max_le_iff] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2.1,h.1.2.2,h.2⟩

structure Regular (D : ReleaseData E M) (k : ℝ) (U : Set Chart.Point) (C v : ℝ → ℝ)
    : Prop extends Oblique.Fall D.track (strength M) (cap M) (durationCap M) where
  patch : Chart.Patch M k U
  all : ∀ t ∈ Ioo 0 D.T, Chart.state M D t ∈ U
  closedH : ContinuousOn D.track.H (Icc 0 D.T)
  closedC : ContinuousOn C (Icc 0 D.T)
  closedV : ContinuousOn v (Icc 0 D.T)
  angleEq : EqOn C D.track.C (Ico 0 D.T)
  velEq : EqOn v D.vOut (Ico 0 D.T)
  vBound : ∀ t ∈ Ioo 0 D.T, |v t| ≤ k * D.T

namespace ReleaseData
variable (D : ReleaseData E M) {U : Set Chart.Point}

def Ready (k : ℝ) (U : Set Chart.Point) := ∃ C v, Regular D k U C v

theorem prepare (N : Chart.Patch M k U)
    (F : Oblique.Fall D.track (strength M) (cap M) (durationCap M))
    (hp : ∀ t ∈ Ioo 0 D.T, Chart.state M D t ∈ U) (hc : D.Clear) (he : D.ε ≤ 1) :
    D.Ready k U := by
  have hw (t : ℝ) (ht : t ∈ Ioo 0 D.T) : |D.W t| ≤ k := by
    rw [← Chart.W_real M D (Ioo_subset_Ico_self ht)]
    exact (N.size _ (hp _ ht)).2
  obtain ⟨C,hc',hf⟩ := F.extend
  obtain ⟨v,hv,hg,hb⟩ := D.outer_extension N.positive he hw
  exact ⟨C,v,F,N,hp,D.H_end hc,hc',hv,hf,hg,hb⟩
end ReleaseData

theorem Remote.ready [CompleteSpace E] {D : ι → ReleaseData E M} (H : Remote L D)
    (hb : ∀ᶠ i in L, (D i).track.a (D i).T = 0) {U : Set Chart.Point} (N : Chart.Patch M k U) :
    ∀ᶠ i in L, (D i).Ready k U := by
  filter_upwards [H.window.fall hb,H.in_patch hb N,H.clear,
    H.thin.eventually (gt_mem_nhds one_pos)] with i hF hp hc he
  exact (D i).prepare N hF hp hc (le_of_lt he)

end Far

end ThreeBody.Release
