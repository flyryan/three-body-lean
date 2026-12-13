module

public import ThreeBody.SpatialVirial

/-! # A trajectory with a finite future cannot keep a positive perimeter -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Run
variable (H : Run M e z)
include H

lemma inertia_ceiling (hd : 0 < d) (hs : 0 ≤ S) (ht : S ≤ t)
    (ho : ∀ u ≥ S, Outside M d b (z u)) (hb : clock M e z t ≤ c) :
    1 + inertia M (z t) ≤
      Real.exp (Real.log (1 + inertia M (z S)) + growth M e d b * c) := by
  let W (u : ℝ) := 1 + inertia M (z u)
  let A := growth M e d b
  have hw (u : ℝ) : 0 < W u :=
    add_pos_of_pos_of_nonneg one_pos (H.valid u).inertia_nonneg
  have hc : Continuous W := continuous_const.add ((inertia_cont M).comp H.full.cont)
  have hh : A * clock M e z S - Real.log (W S) ≤ A * clock M e z t - Real.log (W t) := by
    apply (H.pieces t).compare hs le_rfl ht
      ((continuousOn_const.mul H.clock_cont.continuousOn).sub
        (hc.log (fun u => (hw u).ne')).continuousOn)
    intro u hu hv
    have hd' := ((H.clock_deriv u).const_mul A).sub
      (((H.inertia_rate hv).const_add 1).log (hw u).ne')
    refine ⟨_,?_,hd'⟩
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (hw u)).mpr
    have h := (H.valid u).radial_bound hv hd (ho u hu.1.le)
    rw [mul_right_comm A]
    exact mul_le_mul_of_nonneg_right h (tick_nn _ _ _)
  apply (Real.log_le_iff_le_exp (hw t)).mp
  have ha : 0 < A := growth_pos M e b hd
  change Real.log (W t) ≤ Real.log (W S) + A * c
  linarith only [hh,mul_le_mul_of_nonneg_left hb ha.le,mul_nonneg ha.le (H.clock_nn hs)]

lemma arbitrarily_late : ∃ᶠ s in atTop, Clear z s := by
  rw [frequently_atTop]
  intro s
  obtain ⟨u,hu,h⟩ := (eventually_mem_nhdsWithin.and
    ((H.clear s).filter_mono (nhdsGT_le_nhdsNE s))).exists
  exact ⟨u,(show s < u from hu).le,h⟩

theorem no_floor (hb : BddAbove (lifetime M e z)) (hd : 0 < d) :
    ¬ ∀ᶠ s in atTop, 8*d ≤ R (z s) := by
  intro h
  obtain ⟨S,hs⟩ := eventually_atTop.mp ((eventually_ge_atTop 0).and h)
  have hs' := (hs S le_rfl).1
  have hp := fun u hu => (hs u hu).2
  obtain ⟨c,hc⟩ := hb
  have hb' : ∀ u, clock M e z u ≤ c := fun u => hc ⟨u,rfl⟩
  obtain ⟨b,ho⟩ := H.outside hd hs' hp hb'
  let B := Real.exp (Real.log (1 + inertia M (z S)) + growth M e d b * c)
  let D := allowance M e d b * ((2 + 3 / smallMass M) * B)
  have hl := H.no_trap ⟨c,hc⟩ (mul_pos (by norm_num : (0:ℝ) < 8) hd) (Real.sqrt D)
  obtain ⟨t,ht,h₁,h₂⟩ := (H.arbitrarily_late.and_eventually
    ((eventually_ge_atTop S).and hl)).exists
  have hi : 1 + inertia M (z t) ≤ B := H.inertia_ceiling hd hs' h₁ ho (hb' t)
  apply (h₂ (hp t h₁)).not_ge
  apply Real.le_sqrt_of_sq_le
  apply (norm_square_le _).trans
  apply ((H.valid t).size_bound ht hd (ho t h₁)).trans
  apply mul_le_mul_of_nonneg_left _ (allowance_pos M e b hd).le
  apply (H.valid t).perimeter_bound.trans
  have := small_pos M
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem no_inertia_floor (hb : BddAbove (lifetime M e z)) (hc : 0 < c) :
    ¬ ∀ᶠ s in atTop, c ≤ inertia M (z s) := by
  intro h
  have hd := Real.sqrt_pos.mpr (div_pos hc (large_pos M))
  apply H.no_floor hb (div_pos hd (by norm_num : (0:ℝ) < 8))
  filter_upwards [h] with u hu
  rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact (Real.sqrt_le_iff.mpr ⟨R_nonneg _,(div_le_iff₀' (large_pos M)).mpr
    (hu.trans (H.valid u).above)⟩)

end Run

end ThreeBody.Space
