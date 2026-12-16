module

public import ThreeBody.SpatialRoundingRelative

/-! # Exact relative tolerance and the worst refinement delay -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

variable {B : Box} {δ α β γ : ℝ}

lemma safe (h : Diagram δ α β γ) (ht : Box.Ready D δ B) (he : ε<tolerance B) :
    Relative G D ε := by
  refine ⟨fun y => if y<pivot B then 16 else 18,?_⟩
  intro q M y hM hq hy
  have hp : 0<(q:ℝ) := lt_of_lt_of_le (by norm_num) hM.bounds
  have hn := mul_lt_mul_of_pos_right he hp
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  obtain ⟨hl,hr⟩ := interior h ht
  dsimp only
  rcases ht.around hq with hx|hx
  · have hm : y<pivot B := by
      unfold pivot
      linarith only [h₂,hn,mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr hx)
        (by positivity : 0≤1+tolerance B)]
    rw [ite_eq_left hm]
    exact (h.rational hM.shape.1 hM.shape.2).1.mpr ((ht.smaller hq).mpr hx)
  have hm : pivot B<y := by
    rw [from_right h ht]
    linarith only [h₁,hn,mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr hx)
      (sub_nonneg.mpr hr.le)]
  rw [ite_eq_right hm.not_gt]
  exact (hM.exact h).mpr ((ht.larger hq).mpr hx)

theorem relative (hd : 0<D) (hg : 0<G) :
    Relative G D ε ↔ ε<1/(factor (solve D).1:ℝ) := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have ht := ready hd h
  exact ⟨fun hs => lt_of_not_ge fun he => conflict h ht hg he hs,safe h ht⟩

lemma odd (B : Box) (h : Box.Unit B) : Odd (factor B) := by
  exact ⟨B.l*B.v,by rw [factor,h.det];omega⟩

/-- Uniform rounding recovery n places later is equivalent to the ability
to tolerate arbitrary relative errors of at most 2⁻ⁿ. -/
theorem same_limit (hd : 0<D) (hg : 0<G) (hn : 0<n) :
    (∀ u : ℚ, 0<u → ∀ i, InUnits G D u i → InUnits G D u (i+n)) ↔
      Relative G D (1/(2:ℝ)^n) := by
  obtain ⟨_,_,_,_,h⟩ := diagram
  have ht := ready hd h
  have hx := (scale_size h ht).1
  have hp : (0:ℝ)<factor (solve D).1 := by
    exact_mod_cast (show 0<factor (solve D).1 by omega)
  rw [worst hd hg hn,relative hd hg,one_div_lt_one_div (by positivity) hp]
  norm_cast
  obtain ⟨j,hj⟩ := odd _ ht.toUnit
  obtain ⟨k,hk⟩ := refine_scale hn
  rw [pow_zero,mul_one] at hk
  omega

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
