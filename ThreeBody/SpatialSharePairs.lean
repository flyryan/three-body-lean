module

public import ThreeBody.SpatialShareGaps

/-! # What a ratio measurement has to decide -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Reading
open Cut.Farey
variable {s p : ℚ} {b c x y ε : ℝ} {j n m : ℕ}

structure Pair (s : ℚ) (b c : ℝ) : Prop where
  first : 0<b
  second : 0<c
  den : s.den≤100000
  share : lighter b c=s

def Tally (b c : ℝ) (n : ℕ) : Prop :=
  ∀ {A B}, ListAt (parameter b c) A B → (A∪B).card=n

lemma Pair.answer (h : Pair s b c) : Tally b c n ↔ count s=n := by
  obtain ⟨x,y,j⟩ := splits
  have ht {A B} (i : ListAt (parameter b c) A B) : (A∪B).card=count s := by
    rw [j.count h.first h.second i,h.share,rule j h.den]
  constructor
  · intro fk
    obtain ⟨_,_,i⟩ := catalogue (parameter b c)
    exact (ht i).symm.trans (fk i)
  exact fun hn _ _ i => (ht i).trans hn

def shareOf (n m : ℕ) : ℚ := (min n m:ℕ)/(↑(n+m):ℚ)

lemma integer (hn : 0<n) (hm : 0<m) (ha : n+m≤100000) :
    Pair (shareOf n m) n m := by
  refine ⟨by positivity,by positivity,(Box.denominator _ (by omega : 0<n+m)).trans ha,?_⟩
  simp [shareOf,lighter]

lemma four :
    (∃ b c, Pair west.left b c) ∧ (∃ b c, Pair west.right b c) ∧
    (∃ b c, Pair east.left b c) ∧ (∃ b c, Pair east.right b c) := by
  have a := integer (by decide : 0<6919) (by decide : 0<9686) (by decide)
  have b := integer (by decide : 0<39206) (by decide : 0<54885) (by decide)
  have c := integer (by decide : 0<39269) (by decide : 0<54510) (by decide)
  have d := integer (by decide : 0<4107) (by decide : 0<5701) (by decide)
  exact ⟨⟨_,_,a⟩,⟨_,_,b⟩,⟨_,_,c⟩,⟨_,_,d⟩⟩

lemma distinguish :
    count west.left=3 ∧ count west.right=2 ∧ count east.left=2 ∧ count east.right=0 := by
  have hw := west_unit.ordered
  have he := east_unit.ordered
  have hm := hw.trans step
  simp only [count,ite_eq_left le_rfl,ite_eq_right hw.not_ge,ite_eq_left step.le,
    ite_eq_right hm.not_ge,ite_eq_right (hm.trans he).not_ge,ite_eq_right he.not_ge]
  trivial

end Reading
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
