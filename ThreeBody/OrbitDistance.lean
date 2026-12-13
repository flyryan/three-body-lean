module

public import ThreeBody.OrbitPullback

/-! # Controlling all five scalar differences after the change of clock -/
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
namespace Regular
variable {U : Set Chart.Point} {D₁ D₂ : ReleaseData E M} {C₁ C₂ v₁ v₂ σ : ℝ → ℝ}
    (A : Regular D₁ k U C₁ v₁) (B : Regular D₂ k U C₂ v₂)
    (R : Sync D₁.track D₂.track σ) (he : D₂.ε = D₁.ε)
include A B R he

theorem linked (ht : t ∈ Ioo 0 D₁.T) :
    let P := observed D₁ C₁ v₁ id
    let Q := observed D₂ C₂ v₂ σ
    let d := Binary.delta P Q D₁.track.a t
    |P.f t - Q.f t| ≤ allowance M k * d ∧ |P.S t - Q.S t| ≤ allowance M k * d ∧
    |P.j t - Q.j t| ≤ allowance M k * d ∧ |P.W t - Q.W t| ≤ allowance M k * d ∧
    |P.g t * P.S t - Q.g t * Q.S t - 3*distant M*(P.C t-Q.C t)| ≤ distant M*d := by
  intro P Q d
  let x := Chart.state M D₁ t
  let y := Chart.state M D₂ (σ t)
  have hx : x ∈ U := A.all _ ht
  have hy : y ∈ U := B.all _ (R.inside _ ht)
  have ha := Ioo_subset_Ico_self ht
  have hb := Ioo_subset_Ico_self (R.inside _ ht)
  obtain ⟨hd,hc,hr,hh⟩ :=
    Binary.delta_controls (P := P) (Q := Q) (a := D₁.track.a) (t := t) (A.smallGap _ ht)
  have hgap : Chart.gap x = Chart.gap y := by
    change D₁.ε * D₁.track.a t = D₂.ε * D₂.track.a (σ t)
    rw [he,R.same t (Ioo_subset_Icc_self ht)]
  have hcos : |Chart.C x - Chart.C y| ≤ d := by
    change |D₁.track.C t - D₂.track.C (σ t)| ≤ d
    rw [← A.angleEq ha,← B.angleEq hb]
    exact hc
  have heq : dist x y ≤ d := by
    simp only [Prod.dist_eq,max_le_iff,Real.dist_eq]
    refine ⟨?_,?_,hr,hcos,hh⟩
    · change |D₁.ε - D₂.ε| ≤ d
      rwa [he,sub_self,abs_zero]
    change |Chart.gap x - Chart.gap y| ≤ d
    rwa [hgap,sub_self,abs_zero]
  obtain ⟨hf,hs,hj,hw,_⟩ := A.patch.differences hx hy heq
  have hg := A.patch.change hx hy heq hgap hcos
  have hk : k*d ≤ allowance M k * d := mul_le_mul_of_nonneg_right (allowances M k).1 hd
  dsimp only [x,y] at hf hs hj hw hg
  rw [Chart.f_real M _ ha,Chart.f_real M _ hb] at hf
  rw [Chart.sn_real M _ ha,Chart.sn_real M _ hb] at hs
  rw [Chart.j_real M _ ha,Chart.j_real M _ hb] at hj
  rw [Chart.W_real M _ ha,Chart.W_real M _ hb] at hw
  rw [Chart.g_real M _ ha,Chart.g_real M _ hb,Chart.sn_real M _ ha,Chart.sn_real M _ hb] at hg
  refine ⟨hf.trans hk,hs.trans hk,hj.trans hk,hw.trans hk,?_⟩
  change |D₁.track.g t * D₁.track.S t - D₂.track.g (σ t) * D₂.track.S (σ t) -
    3*distant M*(C₁ t - C₂ (σ t))| ≤ distant M * d
  rw [A.angleEq ha,B.angleEq hb]
  exact hg

end Regular

end Far

end ThreeBody.Release
