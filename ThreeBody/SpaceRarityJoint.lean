module

public import ThreeBody.SpaceRarityActual

/-! # Joint continuity in the light mass split and the contact parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set Filter
open scoped Topology

section
variable {X : Type} [TopologicalSpace X] {s : Set X} {k t : X → ℝ}

/-- Joint continuity, including the edges of the permitted parameter set. -/
lemma axis_on (hk : ContinuousOn k s) (ht : ContinuousOn t s)
    (hz : ∀ i∈s, Zone (k i) (t i)) :
    ContinuousOn (fun i => axis (k i) (t i)) s := by
  intro i hi
  have h := hz i hi
  let a := axis (k i) (t i)
  have hn := h.denom.ne'
  have hc := hk i hi
  have hd := ht i hi
  have hf : ContinuousWithinAt (fun j => factor (k j) (t j)) s i := by
    unfold factor
    fun_prop
  have hg : ContinuousWithinAt (fun j => shareAt (k j) (t j) a) s i := by
    refine ContinuousWithinAt.div (f:=fun j => (525*(k j*t j)-125)*a-225*(k j*t j)+75)
      (g:=fun j => den (t j) (k j*t j)) ?_ ?_ hn
    · fun_prop
    unfold den
    fun_prop
  have hu : ContinuousWithinAt (fun j => pressAt (k j) (t j) a) s i := by
    unfold pressAt press
    fun_prop
  have hv : ContinuousWithinAt (fun j => along (k j) (t j) a) s i := by
    unfold along scale press
    fun_prop
  have hs : ∀ᶠ j in 𝓝[s] i, Positive (k j) (t j) a :=
    ((hu.eventually (lt_mem_nhds h.root.press))).mono
      (fun _ h₁ => ⟨h.root.mean,h₁⟩)
  have hn₁ : Tendsto (fun j => |along (k j) (t j) a|/factor (k j) (t j)) (𝓝[s] i) (𝓝 0) := by
    have hx := hv.abs.div hf h.branch.ne'
    simpa only [ContinuousWithinAt,Pi.div_apply,a,h.root.eq,abs_zero,zero_div] using! hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hn₁
  filter_upwards [self_mem_nhdsWithin,hs] with j hj hp
  have f := hz j hj
  have hh := gap_lower f f.root.toPositive hp
  rw [Real.norm_eq_abs,le_div_iff₀ f.branch]
  have he := congrArg abs (along_sub f (axis (k j) (t j)) a)
  rw [f.root.eq,zero_sub,abs_neg,abs_mul,abs_of_pos (f.branch.trans hh)] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left hh.le (abs_nonneg _)

lemma mate_on (hk : ContinuousOn k s) (ht : ContinuousOn t s)
    (hz : ∀ i∈s, Zone (k i) (t i)) :
    ContinuousOn (fun i => mate (k i) (t i)) s := by
  have ha := axis_on hk ht hz
  have hb : ∀ i∈s, den (t i) (k i*t i)≠0 := fun i hi => (hz i hi).denom.ne'
  unfold mate shareAt share den
  unfold den at hb
  fun_prop (disch:=assumption)

lemma moving_on (e : Expr) (hk : ContinuousOn k s) (ht : ContinuousOn t s)
    (hz : ∀ i∈s, Zone (k i) (t i)) :
    ContinuousOn (fun i => (moving (k i) (t i) e).val) s := by
  simp_rw [moving_val]
  induction e with
  | mean => exact axis_on hk ht hz
  | share => exact mate_on hk ht hz
  | time => exact ht
  | angle => exact hk.mul ht
  | num i => exact continuousOn_const
  | neg _ h => exact h.neg
  | add _ _ h g => exact h.add g
  | sub _ _ h g => exact h.sub g
  | mul _ _ h g => exact h.mul g

end
end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
