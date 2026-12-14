module

public import ThreeBody.SpatialRibbonExact

/-! # Every single reading has an exact ambiguity in each fixed experiment -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover
variable {W : Triple3} {a b : ℝ} {u v : Index → ℝ}

lemma Measurements.enclosed (hu : Measurements M Q W a u)
    (h : Fixed inputRadius M Q W) (ok : certified ws = true) (ha : |a| ≤ 2)
    (i : Index) : (pickOutput i).encloses (a/2) (u i) := by
  obtain ⟨_,_,_,_,_,hh,rfl⟩ := hu.record h (by positivity) radius_spec.2
    (Bool.and_eq_true_iff.mp (proved (ordinary ok))).1 ha
  exact covered hh.estimates i

/-- The ambiguity holds for each fixed calibration of the whole
experiment, using the same physical data as the separation theorem. -/
theorem Fixed.one (h : Fixed inputRadius M Q W)
    (ok : certified ws = true) (i : Index) :
    ∃ a b : ℝ, |a| ≤ 2 ∧ |b| ≤ 2 ∧ a < -1/2 ∧ 1/2 < b ∧
      ∃ u v : Index → ℝ, Measurements M Q W a u ∧ Measurements M Q W b v ∧
        u i = v i := by
  have hb (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : |2*s| ≤ 2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [show |s| ≤ 1 from abs_le.mpr hs]
  choose! g hg using fun s hs => (h.unique_measurements ok (hb s hs)).exists
  have hc : ContinuousOn (fun a => g a i) (Icc (-1:ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε,hε,fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    apply ((hg y hy).close (hg x hx) h ok (hb y hy) (hb x hx) i).trans_lt
    rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have he (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) : (pickOutput i).encloses s (g s i) := by
    have hh := (hg s hs).enclosed h ok (hb s hs) i
    rwa [show 2*s/2=s by ring] at hh
  obtain ⟨x,hx,y,hy,hi,_⟩ := ambiguous i hc he
  have h₁ : x ∈ Icc (-1:ℝ) 1 := ⟨hx.1.le,by linarith [hx.2]⟩
  have h₂ : y ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hy.1],hy.2.le⟩
  exact ⟨_,_,hb _ h₁,hb _ h₂,by linarith [hx.2],by linarith [hy.1],
    g x,g y,hg x h₁,hg y h₂,hi⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun
