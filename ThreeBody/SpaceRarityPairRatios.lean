module

public import ThreeBody.SpaceRarityPairLinear

/-! # Exactly which rational mass comparisons recover the whole field -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical.Mix
open IntermediateField Module

variable {q x : ℝ} {m n : Mix}

def symmetric (m : Mix) := m.b=m.c

lemma symm_eval (hs : m.symmetric) (q x : ℝ) : m.eval q x ∈ ℚ⟮q⟯ := by
  have he : m.eval q x = m.a*q + m.c := by
    unfold eval
    rw [show m.b=m.c from hs]
    ring
  rw [he]
  exact add_mem (mul_mem (rational_in _ _) (mem_adjoin_simple_self _ _)) (rational_in _ _)

/-- A nonconstant observation can lose the quadratic information exactly
when both readings give identical weights to the two smaller masses. -/
theorem base_test (h : Optimal q x) (hn : n.nonzero) (hm : ¬m.proportional n) :
    m.eval q x / n.eval q x ∈ ℚ⟮q⟯ ↔ m.symmetric ∧ n.symmetric := by
  refine ⟨?_, fun g => div_mem (symm_eval g.1 _ _) (symm_eval g.2 _ _)⟩
  intro hu
  let u := m.eval q x / n.eval q x
  have he : u * n.eval q x=m.eval q x := div_mul_cancel₀ _ (eval_ne h hn)
  have hp (p : Mix) : p.a*q+(p.c:ℝ) ∈ ℚ⟮q⟯ :=
    add_mem (mul_mem (rational_in _ _) (mem_adjoin_simple_self _ _)) (rational_in _ _)
  have hv (p : Mix) : (p.b:ℝ)-p.c ∈ ℚ⟮q⟯ := sub_mem (rational_in _ _) (rational_in _ _)
  change u ∈ ℚ⟮q⟯ at hu
  have hc := separate (outside h) (sub_mem (hv m) (mul_mem hu (hv n)))
    (sub_mem (hp m) (mul_mem hu (hp n))) (by
      unfold eval at he
      linarith only [he])
  have hd := sub_eq_zero.mp hc.1
  by_cases hh : (n.b:ℝ)-n.c = 0
  · rw [hh,mul_zero] at hd
    exact ⟨by exact_mod_cast sub_eq_zero.mp hd,by exact_mod_cast sub_eq_zero.mp hh⟩
  have hz : u=((m.b:ℝ)-m.c)/(n.b-n.c) := (eq_div_iff hh).mpr hd.symm
  have hr : u ∈ (⊥ : IntermediateField ℚ ℝ) := by
    rw [hz]
    exact div_mem (sub_mem (rational_in _ _) (rational_in _ _))
      (sub_mem (rational_in _ _) (rational_in _ _))
  exact (hm ((ratio_rat h hn).mp hr)).elim

theorem base_case (h : Optimal q x) (hn : n.nonzero) (hm : ¬m.proportional n)
    (hb : m.symmetric ∧ n.symmetric) :
    ℚ⟮m.eval q x / n.eval q x⟯ = ℚ⟮q⟯ :=
  (arrangement h).below ((base_test h hn hm).mpr hb) (fun hc => hm ((ratio_rat h hn).mp hc))

theorem full_case (h : Optimal q x) (hn : n.nonzero) (hm : ¬m.proportional n)
    (hb : ¬(m.symmetric ∧ n.symmetric)) :
    ℚ⟮m.eval q x / n.eval q x⟯ = ℚ⟮x⟯ := by
  have hx := mem_adjoin_simple_self ℚ x
  have hq := (arrangement h).base (mem_adjoin_simple_self ℚ q)
  exact (arrangement h).generates (div_mem (m.eval_mem hq hx) (n.eval_mem hq hx))
    (fun hc => hb ((base_test h hn hm).mp hc))

end Critical.Mix

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
