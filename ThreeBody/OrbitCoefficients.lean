module

public import ThreeBody.OrbitChart

/-! # Evaluating the chart on an actual Newtonian fall -/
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

lemma sn_real (D : ReleaseData E M) (ht : t ∈ Ico 0 D.T) :
    sn (state M D t) = D.track.S t := by
  have hq := D.first.rank _ ht
  have h := angle M hq
  change √(1-cosine M (D.q t) ^ 2) = sine M (D.q t)
  rw [show 1-cosine M (D.q t) ^ 2 = sine M (D.q t) ^ 2 by linarith,
    Real.sqrt_sq (sine_pos M hq).le]

lemma j_real (D : ReleaseData E M) (ht : t ∈ Ico 0 D.T) :
    angularTerm M (state M D t) = D.track.j t := by
  have hm := combined_pos M
  have hy := radius_pos M (D.first.rank _ ht)
  have he := D.small
  change scaleSpin M * D.ε^2 / (D.ε * radius M (D.q t))^2 = recoil M (D.q t)
  rw [recoil,← mu_radius,scaleSpin]
  field_simp

lemma W_real (D : ReleaseData E M) (ht : t ∈ Ico 0 D.T) :
    W M (state M D t) = D.W t := by
  rw [W,left_real M D ht,right_real M D ht]
  rfl

lemma g_real (D : ReleaseData E M) (ht : t ∈ Ico 0 D.T) :
    g M (state M D t) = D.track.g t := by
  rw [g,G,left_real M D ht,right_real M D ht]
  rfl

lemma f_real (D : ReleaseData E M) (ht : t ∈ Ico 0 D.T) :
    f M (state M D t) = D.track.f t := by
  rw [f,g_real M D ht,left_real M D ht,right_real M D ht]
  rfl

end Chart

end Far

end ThreeBody.Release
