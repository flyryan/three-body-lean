module

public import ThreeBody.SpatialProfileContrast

/-! # Reducing uniform guarantees to a single limiting position in the band -/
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
/-- A failure arbitrarily close to the tuned speed would have witnesses
whose bounded coordinates converge along a subsequence. -/
lemma bad_sequence (H : Curve φ)
    (Bad : ∀ k, Sweep (φ k) k → ℝ → Prop)
    (h : ∃ᶠ k in 𝓝[>] H.tuned, ∃ G t, 0 ≤ t ∧ Bad k G t) :
    ∃ (u v : ℕ → ℝ) (G : ∀ j, Sweep (φ (u j)) (u j)) (x : ℝ),
      Tendsto u atTop (𝓝[>] H.tuned) ∧
      Tendsto (fun j => bias (u j-H.tuned) (v j)) atTop (𝓝 x) ∧
      (∀ j, 0 ≤ v j) ∧ (∀ j, Bad (u j) (G j) (v j)) := by
  obtain ⟨u,hu,hh⟩ := exists_seq_forall_of_frequently h
  choose G v hv hb using hh
  obtain ⟨x,_,ns,hns,hx⟩ := isCompact_Icc.tendsto_subseq
    (x:=fun j => bias (u j-H.tuned) (v j)) (fun _ => bias_range _ _)
  exact ⟨u ∘ ns,v ∘ ns,fun j => G (ns j),x,hu.comp hns.tendsto_atTop,hx,
    fun j => hv (ns j),fun j => hb (ns j)⟩

lemma band_late (ha : 0 < a) (hb : 0 < b) (hu : Tendsto u atTop (𝓝[>] H.tuned))
    (hv : ∀ j, 0 ≤ v j)
    (h : ∀ j, |(u j-H.tuned)*(v j)^2-a| ≤ b*((u j-H.tuned)*(v j)^2)) :
    Tendsto v atTop atTop := by
  refine tendsto_atTop.2 fun T => ?_
  have hz := ((hu.mono_right nhdsWithin_le_nhds).sub_const H.tuned).mul_const (T^2)
  have h₀ := hz.const_mul (1+b)
  rw [sub_self,zero_mul,mul_zero] at h₀
  filter_upwards [h₀.eventually (gt_mem_nhds ha),hu.eventually self_mem_nhdsWithin] with j hj hk
  by_contra! ht
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv j) ht.le 2)
    (show 0 ≤ u j-H.tuned from sub_nonneg.mpr (le_of_lt hk))
  linarith only [(abs_le.mp (h j)).1,hj,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+b)]

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
