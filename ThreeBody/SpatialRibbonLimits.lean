module

public import ThreeBody.SpatialRibbonOverlap

/-! # Limits on recovery from input uncertainty and corrupted measurements -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover

lemma Observed.from_inputs (hm : 0 < m) (hr : r ≤ 1/65536) (ok : verify m r ws = true)
    (hl : |l| ≤ 2) (h : Inputs (r:ℝ) l M Q V) (H : MaximalFlight M Q V D F)
    {τ : Fin 7 → ℝ} (ht : Record F x τ) :
    Observed r l (measure F τ) := by
  have hp := uniform (x := l/2) hm hr (Bool.and_eq_true_iff.mp ok).1 (half_unit hl)
    (by rwa [show 2*(l/2) = l by ring]) H
  obtain ⟨σ,hs,_⟩ := hp.unique
  rw [hs.unique ht] at hs
  exact ⟨hl,M,Q,V,D,F,τ,h,H,hp.domain,hs,rfl⟩

/-- Even with all fourteen exact physical observations, no method can
distinguish the two nominal multipliers at the ends of the overlap. -/
theorem tolerance_limit (hm : 0 < m) (hr : r ∈ Icc (0:ℚ) (1/65536))
    (ok : verify m r ws = true) :
    ∃ u, Observed r (-(500*(r:ℝ))) u ∧ Observed r (500*(r:ℝ)) u ∧
      ∀ estimate : (Index → ℝ) → ℝ,
        500*(r:ℝ) ≤ |estimate u - (-(500*(r:ℝ)))| ∨
        500*(r:ℝ) ≤ |estimate u - 500*(r:ℝ)| := by
  have hn : 0 ≤ (r:ℝ) := by exact_mod_cast hr.1
  have hb : (r:ℝ) ≤ 1/65536 := by simpa using (Rat.cast_le (K := ℝ)).mpr hr.2
  have c : |500*(r:ℝ)| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨M,Q,V,h,g⟩ := (overlap (a := -(500*(r:ℝ))) (b := 500*(r:ℝ)) (e := (r:ℝ))).mpr
    (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨D,F,H,hp,_⟩ := answer hm hr.2 ok c g
  obtain ⟨τ,ht,_⟩ := hp.unique
  refine ⟨measure F τ,Observed.from_inputs hm hr.2 ok (by rwa [abs_neg]) h H ht,
    Observed.from_inputs hm hr.2 ok c g H ht,?_⟩
  intro estimate
  by_cases hv : 0 ≤ estimate (measure F τ)
  · exact Or.inl (le_trans (by linarith) (le_abs_self _))
  exact Or.inr (le_trans (by linarith) (neg_le_abs _))

/-- Seven bad rational readings are enough to hide which endpoint
generated the data, even with no uncertainty about the input constants. -/
theorem half_lost (hm : 0 < m) (hr : r ∈ Icc (0:ℚ) (1/65536))
    (ok : verify m r ws = true) {η : ℝ} (hn : 0 < η) :
    ∃ u v g, Observed r (-2) u ∧ Observed r 2 v ∧
      Consistent 7 η g u ∧ Consistent 7 η g v ∧
      ∀ estimate : (Index → ℚ) → ℝ, 2 ≤ |estimate g - (-2)| ∨ 2 ≤ |estimate g - 2| := by
  obtain ⟨u,hu⟩ := attainable (l := -2) hm hr ok (by norm_num)
  obtain ⟨v,hv⟩ := attainable (l := 2) hm hr ok (by norm_num)
  obtain ⟨g,hg⟩ := seven_errors hn u v
  exact ⟨u,v,g,hu,hv,hg⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun
