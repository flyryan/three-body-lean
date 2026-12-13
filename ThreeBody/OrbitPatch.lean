module

public import ThreeBody.OrbitSmooth
public import ThreeBody.OrbitCoefficients

/-! # A single neighborhood and constant for all synchronized comparisons -/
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

namespace Chart
variable (M : Masses)

structure Patch (k : ℝ) (U : Set Point) : Prop where
  positive : 0 < k
  near : U ∈ 𝓝 origin
  size : ∀ p ∈ U, |distOut p| ≤ k ∧ |W M p| ≤ k
  first : ∀ p ∈ U, |slope M p - 3*distant M| ≤ distant M / 2
  second : ∀ p ∈ U, k * (|C p|+|gap p|) ≤ distant M / 2
  lip : ∀ p ∈ U, ∀ q ∈ U, dist (values M p) (values M q) ≤ k * dist p q

lemma exists_patch : ∃ k U, Patch M k U := by
  obtain ⟨L,U,hU,hL⟩ := (values_smooth M).exists_lipschitzOnWith
  let K : ℝ := L + |W M origin| + 2
  have hk : 0 < K := by unfold K; positivity
  have hl : (L:ℝ) ≤ K := by unfold K; linarith [abs_nonneg (W M origin)]
  have hd : ContinuousAt distOut origin := by unfold distOut; fun_prop
  have hw := (W_smooth M).continuousAt
  have hs : ContinuousAt (slope M) origin :=
    (values_smooth M).continuousAt.snd.snd.snd.snd.fst
  have hc : ContinuousAt (fun p => K * (|C p|+|gap p|)) origin := by
    unfold C gap
    fun_prop
  have hn : (0:ℝ) ≤ (L:ℝ) := by positivity
  have h₁ : |distOut origin| < K := by
    simp only [distOut,origin,abs_one]
    unfold K
    linarith [abs_nonneg (W M origin)]
  have h₂ : |W M origin| < K := by unfold K; linarith only [hn]
  have h₃ : |slope M origin - 3*distant M| < distant M / 2 := by
    rw [slope_zero,sub_self,abs_zero]
    exact half_pos (distant_pos M)
  have h₄ : K * (|C origin|+|gap origin|) < distant M / 2 := by
    simpa [C,gap,origin] using half_pos (distant_pos M)
  let V := {p | p ∈ U ∧ |distOut p| < K ∧ |W M p| < K ∧
    |slope M p - 3*distant M| < distant M / 2 ∧ K * (|C p|+|gap p|) < distant M / 2}
  have hv : V ∈ 𝓝 origin := by
    filter_upwards [hU,hd.abs.eventually (gt_mem_nhds h₁),hw.abs.eventually (gt_mem_nhds h₂),
      (hs.sub continuousAt_const).abs.eventually (gt_mem_nhds h₃),
      hc.eventually (gt_mem_nhds h₄)] with p h h₁ h₂ h₃ h₄
    exact ⟨h,h₁,h₂,h₃,h₄⟩
  refine ⟨K,V,hk,hv,fun _ h => ⟨h.2.1.le,h.2.2.1.le⟩,fun _ h => h.2.2.2.1.le,
    fun _ h => h.2.2.2.2.le,?_⟩
  intro p hp q hq
  exact (hL.dist_le_mul _ hp.1 _ hq.1).trans (mul_le_mul_of_nonneg_right hl dist_nonneg)

end Chart

end Far

end ThreeBody.Release
