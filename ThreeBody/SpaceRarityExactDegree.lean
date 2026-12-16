module

public import ThreeBody.SpaceRarityExchange

/-! # Exact algebraic degree of the ratio at the first transition -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut

theorem Break.degree {s : ℝ} (h : Break s) :
    IsAlgebraic ℚ (11/s) ∧ (minpoly ℚ (11/s)).natDegree=29 := by
  have ha := Place.Strip.exact_degree (l:=Certificate.transition) (p:=151)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun _ h₀ => (Certificate.twenty_nine h₀).trans (by rw [Certificate.counts.1])) h.algebraic
  obtain ⟨hb,he⟩ := exchange_degree h.positive.ne' ha.1
  exact ⟨hb,he.trans (ha.2.trans (by rw [Certificate.counts.1]))⟩

end Cut

namespace Diagram
variable {d a b c d' a' b' c' : ℝ}

lemma threshold_le (h : Diagram d a b c) (g : Diagram d' a' b' c') : d'≤d := by
  obtain ⟨M,_,_,_,_,hh,hk,hr⟩ := Arc.set_ratio
    (show (0:ℝ)<41 by norm_num) (show (0:ℝ)<59 by norm_num) zero_lt_one
    (show 1≤d by linarith [h.order.1]) (show (1:ℝ)+41*59/(41-59)^2=Cut.K by norm_num [Cut.K])
  have he := (h.short (M:=M) (by rwa [hh])).symm.trans (g.short (M:=M) (by rwa [hh]))
  rw [hh,hr] at he
  exact le_of_not_gt (mt he.mpr (lt_irrefl _))

theorem unique (h : Diagram d a b c) (g : Diagram d' a' b' c') :
    d=d' ∧ a=a' ∧ b=b' ∧ c=c' := by
  have hb := (h.special.all.left b).trans (g.special.all.left b).symm
  have ha := (h.special.all.right a).trans (g.special.all.right a).symm
  have hc := (h.special.all.right c).trans (g.special.all.right c).symm
  simp only [Finset.mem_insert,Finset.mem_singleton,eq_self,true_iff,true_or,or_true] at hb ha hc
  refine ⟨le_antisymm (g.threshold_le h) (h.threshold_le g),?_,hb,?_⟩
  · exact ha.resolve_right (by linarith only [h.special.low,g.special.high])
  exact hc.resolve_left (by linarith only [h.special.high,g.special.low])

/-- The boundary ratio has exact algebraic degree twenty-nine over ℚ. -/
theorem degree (h : Diagram d a b c) : IsAlgebraic ℚ d ∧ (minpoly ℚ d).natDegree=29 := by
  obtain ⟨s,g⟩ := Cut.exists_break
  have h₁ : Diagram (11/s) a b c := ⟨g.bounds,h.special,fun hk => g.short_iff hk⟩
  rw [(h.unique h₁).1]
  exact g.degree

theorem irrational (h : Diagram d a b c) (q : ℚ) : d≠q ∧ a≠q ∧ b≠q ∧ c≠q := by
  refine ⟨fun hq => ?_,h.special.real_only q⟩
  have hl : (minpoly ℚ d).natDegree=1 :=
    minpoly.natDegree_eq_one_iff.mpr ⟨q,hq.symm⟩
  have hu := h.degree.2
  omega

theorem rational {M : Masses} {q : ℚ} (h : Diagram d a b c)
    (hk : curvature (heaviest M)=Cut.K) (hr : ratio (heaviest M)=q) :
    (price M 16 ↔ (q:ℝ)<d) ∧ (price M 18 ↔ d<(q:ℝ)) :=
  ⟨(h.affordable hk hr).1,(h.affordable hk hr).2.trans
    ⟨fun hl => hl.lt_of_ne (h.irrational q).1,le_of_lt⟩⟩

end Diagram

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
