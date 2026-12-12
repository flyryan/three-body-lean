module

public import ThreeBody.RegularPieces

/-! # A quadratic size bound and the angular momentum obstruction at total collision -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Sundman
variable {T a b t s : ℝ} {good : ℝ → Prop}

/-- I is centered moment of inertia, e centered energy, K twice centered
kinetic energy, W half the derivative of I minus e*t. At singular points
only continuity of I and W is required, with no endpoint condition on W. -/
structure Approach (T e : ℝ) (good : ℝ → Prop) (I W K : ℝ → ℝ) : Prop where
  time : 0 < T
  pieces : Pieces T good
  size : ContinuousOn I (Icc 0 T)
  positive : ∀ t ∈ Ico 0 T, 0 < I t
  collision : I T = 0
  rate : ContinuousOn W (Ico 0 T)
  kinetic : ∀ t ∈ Ioo 0 T, good t → 0 ≤ K t
  size_deriv : ∀ t ∈ Ioo 0 T, good t → HasDerivAt I (2*(W t+e*t)) t
  rate_deriv : ∀ t ∈ Ioo 0 T, good t → HasDerivAt W (K t/2) t

variable {e : ℝ} {I W K : ℝ → ℝ}
namespace Approach
variable (H : Approach T e good I W K)
include H

theorem increasing : MonotoneOn W (Ico 0 T) := by
  intro a ha b hb hab
  refine H.pieces.compare ha.1 hb.2.le hab (H.rate.mono
    (fun _ h => ⟨ha.1.trans h.1,h.2.trans_lt hb.2⟩)) ?_
  intro t ht hg
  have h : t ∈ Ioo 0 T := ⟨ha.1.trans_lt ht.1,ht.2.trans hb.2⟩
  exact ⟨_,div_nonneg (H.kinetic _ h hg) (by norm_num),H.rate_deriv _ h hg⟩

theorem quadratic (ha : a ∈ Ico 0 T) :
    I a + (2*W a + e*(T+a))*(T-a) ≤ 0 := by
  let f := fun s => I s - 2*W a*s - e*s^2
  have hc : ContinuousOn f (Icc a T) := by
    have hi := H.size.mono (Icc_subset_Icc_left ha.1)
    exact (hi.sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hh : f a ≤ f T := by
    apply H.pieces.compare ha.1 le_rfl ha.2.le hc
    intro s hs hg
    have ht : s ∈ Ioo 0 T := ⟨ha.1.trans_lt hs.1,hs.2⟩
    have he := H.increasing ha (Ioo_subset_Ico_self ht) hs.1.le
    refine ⟨_,?_,((H.size_deriv s ht hg).sub ((hasDerivAt_id' s).const_mul (2*W a))).sub
      (((hasDerivAt_id' s).pow 2).const_mul e)⟩
    norm_num
    linarith only [he]
  unfold f at hh
  rw [H.collision] at hh
  linarith only [hh]

theorem rate_bound (ha : a ∈ Ico 0 T) : W a < |e| * T := by
  have hn : 2*W a + e*(T+a) < 0 := by
    by_contra! hh
    linarith only [H.positive _ ha,H.quadratic ha,mul_nonneg hh (sub_nonneg.mpr ha.2.le)]
  have hh := mul_le_mul (neg_le_abs e) (show T+a ≤ 2*T by linarith only [ha.2])
    (add_nonneg H.time.le ha.1) (abs_nonneg _)
  linarith only [hn,hh]

theorem remaining (ha : a ∈ Ico 0 T) :
    I a ≤ 2*(|W 0|+|e| * T+1)*(T-a) := by
  have h₀ := H.increasing (left_mem_Ico.mpr H.time) ha ha.1
  have hh := mul_le_mul (neg_le_abs e) (show T+a ≤ 2*T by linarith only [ha.2])
    (add_nonneg H.time.le ha.1) (abs_nonneg _)
  have h : -(2*W a + e*(T+a)) ≤ 2*(|W 0|+|e| * T+1) := by
    linarith only [h₀,hh,neg_le_abs (W 0)]
  linarith only [H.quadratic ha,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha.2.le)]

/-- If a conserved scalar J satisfies a Cauchy bound by I times K, then J
vanishes at a total collision. The argument uses the last half of a
remaining interval and works even when ordinary times have many breaks. -/
theorem obstruction {J A : ℝ} (hA : 0 < A)
    (hJ : ∀ t ∈ Ioo 0 T, good t → J^2 ≤ A*I t*K t) : J = 0 := by
  by_contra hn
  let C := 2*(|W 0|+|e| * T+1)
  have hc : 0 < C := by have := H.time; unfold C; positivity
  let δ := J^2/(4*A*C)
  have hδ : 0 < δ := div_pos (sq_pos_of_ne_zero hn) (by positivity)
  let B := W '' Ico 0 T
  have hne : B.Nonempty := ⟨W 0,0,left_mem_Ico.mpr H.time,rfl⟩
  have hb : BddAbove B := by
    refine ⟨|e| * T,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact (H.rate_bound hu).le
  obtain ⟨_,⟨a,ha,rfl⟩,hd⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup B) hδ)
  let b := (a+T)/2
  have h₁ : a < b := by unfold b; linarith only [ha.2]
  have h₂ : b < T := by unfold b; linarith only [ha.2]
  have h₃ : 0 < T-a := sub_pos.mpr ha.2
  have h₄ : W b ≤ sSup B := le_csSup hb ⟨b,⟨ha.1.trans h₁.le,h₂⟩,rfl⟩
  have h₅ : Icc a b ⊆ Ico 0 T := fun _ h => ⟨ha.1.trans h.1,h.2.trans_lt h₂⟩
  let k := J^2/(2*A*C*(T-a))
  have h₆ : k*(b-a) = δ := by unfold k b δ; field_simp; ring
  have h₇ : k*(b-a) ≤ W b - W a := by
    refine H.pieces.slope ha.1 h₂.le h₁.le (H.rate.mono h₅) ?_
    intro t ht hg
    have hu : t ∈ Ioo 0 T := ⟨ha.1.trans_lt ht.1,ht.2.trans h₂⟩
    refine ⟨_,?_,H.rate_deriv _ hu hg⟩
    have hi : I t ≤ C*(T-a) := (H.remaining (Ioo_subset_Ico_self hu)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.le T) hc.le)
    have hh := (hJ _ hu hg).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi hA.le) (H.kinetic _ hu hg))
    apply (div_le_iff₀ (by positivity : 0 < 2*A*C*(T-a))).mpr
    linarith only [hh]
  linarith only [hd,h₄,h₆,h₇]

end Approach
end Sundman

end ThreeBody
