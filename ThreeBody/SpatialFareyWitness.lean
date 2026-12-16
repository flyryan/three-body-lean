module

public import ThreeBody.SpatialFareyWindow

/-! # All possible orders and a simplest physical example of each -/
@[expose] public section
open Set
namespace ThreeBody.Space
namespace Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
variable {D n m k l : ℕ} {q p : ℚ} {G ε y d a b c : ℝ} {M : Masses}


variable {e : ℚ}

/-- Ask whether order n is possible. If so, return an admissible q with
the smallest possible denominator among the witnesses for that order. -/
def witness (D : ℕ) (p e : ℚ) (n : ℕ) : Option ℚ :=
  let t := window D p e n
  Segment.select D t.1 t.2

def Match (G : ℝ) (D : ℕ) (p e : ℚ) (n : ℕ) (q : ℚ) : Prop :=
  q.den≤D ∧ |p-q|≤e ∧ ∃ M, Input G q M ∧ price M n

theorem witnessed (hd : 0<D) (hg : 0<G) (hw : witness D p e n=some q) :
    Match G D p e n q ∧ ∀ r, Match G D p e n r → q.den≤r.den := by
  have hz := start_nonneg D p e n
  obtain ⟨hl,hr,hq⟩ := Segment.selected hz hw
  refine ⟨⟨hq,(window_ok hd hg hq).mp ⟨hl,hr⟩⟩,?_⟩
  intro r ht
  have he := (window_ok hd hg ht.1).mpr ht.2
  simp only [witness,Segment.select] at hw
  split at hw
  case isFalse => contradiction
  rw [←Option.some.inj hw]
  exact (Segment.candidate_ok hz (hl.trans hr)).2 _ he.1 he.2

theorem all_orders (hd : 0<D) (hg : 0<G) :
    (witness D p e n).isSome=true ↔ ∃ q, Match G D p e n q := by
  rw [witness,Segment.hit (start_nonneg D p e n)]
  exact ⟨fun ⟨q,hl,hr,hh⟩ => ⟨q,hh,(window_ok hd hg hh).mp ⟨hl,hr⟩⟩,by
    rintro ⟨q,hq,he,hm⟩
    obtain ⟨hl,hr⟩ := (window_ok hd hg hq).mpr ⟨he,hm⟩
    exact ⟨q,hl,hr,hq⟩⟩

theorem exhaustive (hd : 0<D) (hg : 0<G) :
    ((witness D p e 16).isSome=true ∨ (witness D p e 18).isSome=true) ↔
      ∃ q M, q.den≤D ∧ |p-q|≤e ∧ Input G q M := by
  rw [all_orders hd hg,all_orders hd hg]
  constructor
  · rintro (⟨q,hq,he,M,hm,_⟩|⟨q,hq,he,M,hm,_⟩) <;> exact ⟨q,M,hq,he,hm⟩
  rintro ⟨q,M,hq,he,hm⟩
  have hw : Match G D p e (quick q) q := ⟨hq,he,M,hm,hm.correct⟩
  rcases options hm hm.correct with ht|ht
  · exact Or.inl ⟨q,ht ▸ hw⟩
  exact Or.inr ⟨q,ht ▸ hw⟩

end Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
end ThreeBody.Space
