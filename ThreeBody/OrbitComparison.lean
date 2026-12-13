module

public import ThreeBody.OrbitDistance

/-! # Matching two physical binary releases at the same scale -/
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

theorem pair :
    Binary.Pair (observed D₁ C₁ v₁ id) (observed D₂ C₂ v₂ σ) D₁.track.a
      D₁.T D₁.ε (strength M) (distant M) (allowance M k) := by
  exact ⟨D₁.small,D₁.first.time,A.cap.trans (allowances M k).2.2.2.1,A.ac,A.unit,A.binary,
    A.smallGap,A.da,A.pullback A.toFall.identity (fun t _ => hasDerivAt_id' t) rfl,
    B.pullback R R.deriv he,fun t ht => A.linked B R he ht⟩

theorem equal
    (hsmall : D₁.ε < Binary.cutoff (strength M) (distant M) (allowance M k)) :
    D₁.track.C 0 = D₂.track.C 0 ∧ D₁.T = D₂.T ∧ ∀ t ∈ Ioo 0 D₁.T,
      D₁.track.C t = D₂.track.C t ∧ D₁.rOut t = D₂.rOut t ∧
      D₁.vOut t = D₂.vOut t ∧ D₁.track.H t = D₂.track.H t ∧
      D₁.track.u t = D₂.track.u t ∧ D₁.track.a t = D₂.track.a t := by
  have P := A.pair B R he
  have hp := P.of_cutoff (strength_pos M) (distant_pos M) hsmall
  have hc (t) (ht : t ∈ Icc 0 D₁.T) : σ t = t :=
    P.same_clock hp R.cont R.zero R.deriv ht
  have hd : D₁.T = D₂.T := (hc D₁.T (right_mem_Icc.mpr D₁.first.time.le)).symm.trans R.last
  have hz : C₁ 0 = C₂ (σ 0) := hp.angle
  rw [R.zero,A.startC,B.startC] at hz
  refine ⟨hz,hd,?_⟩
  intro t ht
  have h := hp.agree t ht
  have hi := Ioo_subset_Icc_self ht
  have heq := R.same t hi
  have ha := Ioo_subset_Ico_self ht
  have hb := Ioo_subset_Ico_self (R.inside t ht)
  simp only [observed,Function.comp_apply,id_eq,A.angleEq ha,B.angleEq hb,A.velEq ha,
    B.velEq hb] at h
  rw [hc t hi] at h heq
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,heq.symm⟩

end Regular

end Far

end ThreeBody.Release
