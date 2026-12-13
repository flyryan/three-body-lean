module

public import ThreeBody.TiltSwitch

/-! # Bounds simultaneous over every sufficiently remote triangle -/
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

abbrev Starts (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {Q : Bodies E // triangle Q}

def farFilter (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Masses) :=
  comap (fun Q : Starts E => ratio M Q.val) (𝓝[>] 0)

lemma tends (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : Masses) :
    Tendsto (fun Q : Starts E => ratio M Q.val) (farFilter E M) (𝓝 0) :=
  tendsto_comap.mono_right nhdsWithin_le_nhds

lemma uniform (M : Masses) {P : Bodies E → Prop}
    (h : ∀ᶠ Q in farFilter E M, P Q.val) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q : Bodies E, triangle Q → ratio M Q = e → P Q := by
  obtain ⟨s,hs,hi⟩ := mem_comap.mp h
  filter_upwards [hs] with e he Q hq hr
  exact hi (a := (⟨Q,hq⟩ : Starts E)) (show ratio M Q ∈ s from hr.symm ▸ he)

theorem uniform_endpoint (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q : Bodies E, triangle Q → ratio M Q = e →
      lineup (landing M Q) ∧ SmallPair (landing M Q) :=
  uniform M (endpoint M (fun Q : Starts E => Q.property) (tends E M))

theorem uniform_sides (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) (hd : 0 < d) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q : Bodies E, triangle Q → ratio M Q = e →
      (switch M+d ≤ tilt M Q → InOrder (landing M Q) 1) ∧
      (tilt M Q ≤ switch M-d → InOrder (landing M Q) (-1)) :=
  uniform M (sides M (fun Q : Starts E => Q.property) (tends E M) hd)

theorem uniform_localization (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) (hd : 0 < d) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q : Bodies E, triangle Q → ratio M Q = e →
      PairHit (landing M Q) → |tilt M Q - switch M| < d :=
  uniform M (binary_localization M (fun Q : Starts E => Q.property) (tends E M) hd)

lemma hit_iff (hl : lineup Q) (hs : SmallPair Q) :
    PairHit Q ↔ left Q = right Q := by
  constructor
  · intro h
    rw [left,right,h.1]
  intro h
  have hh : 0 < left Q := (norm_nonneg _).trans_lt hs.1
  have hv : left Q + ‖x Q‖ = right Q ∨ left Q + right Q = ‖x Q‖ ∨
      ‖x Q‖ + right Q = left Q := line_distances hl
  have hx : ‖x Q‖ = 0 := by rcases hv with h₁|h₁|h₁ <;> linarith only [h,h₁,hh,hs.1]
  exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp hx)).symm,
    fun hn => hh.ne' (by rw [left,hn,sub_self,norm_zero])⟩

end Far

end ThreeBody.Release
