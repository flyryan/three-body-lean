module

public import LineBalance.Sites

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

open EqualStep

theorem reflected (h : Steady m (row a b a) κ) :
    Steady (m ∘ EqualStep.flip) (row a b a) κ := by
  have r (i : Label) :
      -(row a b a (EqualStep.flip i))+(a+b+a)=row a b a i := by
    have k:=mirror_of_outer a b i 0
    change row a b a (EqualStep.flip i)-(a+b+a)=0-row a b a i at k
    linarith
  have s:=translate (h.permutation EqualStep.flip).reflect (a+b+a)
  simpa only [Function.comp_apply,r] using s

lemma alternate_orders (p : 0<κ) (s : Alternates (delta m n κ κ)) :
    m 0<n 0 ∧ n 1<m 1 := by
  obtain ⟨l,h⟩:=s.signs (i:=0) (j:=1) (.inl rfl) (.inl rfl)
  exact ⟨(mul_lt_mul_iff_right₀ p).mp (sub_neg.mp l),
    (mul_lt_mul_iff_right₀ p).mp (sub_pos.mp h)⟩

/-- At equal outer gaps, the two mass discrepancies have opposite signs
unless both vanish. No value for either spin or offset is needed. -/
theorem signs (p : ∀ i,0<m i) (g : OptionAt m a b a) :
    PairedOrder m ∨ (m 0<m 3 ∧ m 2<m 1) ∨ (m 3<m 0 ∧ m 1<m 2) := by
  rcases forced p g with k|⟨κ,h⟩
  · exact .inl k.1
  obtain ⟨l,r,u⟩:=g.positive
  have t:=increasing l r u
  have w:= h.positive p t.injective
  rcases scaled_gap t h (reflected h) with e|e|e
  · left
    have v (i : Label) : m i=m (EqualStep.flip i):=
      mul_left_cancel₀ w.ne' (sub_eq_zero.mp (congrFun e i))
    exact ⟨v 0,v 1⟩
  · exact .inr (.inl (alternate_orders w e))
  exact .inr (.inr (alternate_orders w e))

lemma middle_pair (p : ∀ i,0<m i) (g : OptionAt m a b a) :
    m 1=m 2 ↔ m 0=m 3 := by
  rcases signs p g with k|⟨l,r⟩|⟨l,r⟩
  · exact iff_of_true k.2 k.1
  · exact iff_of_false r.ne' l.ne
  exact iff_of_false r.ne l.ne'

theorem middle (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (g : OptionAt m a b c) (f : OptionAt n a b c)
    (z : m 1≠m 2) (r : m 1=n 1) (s : m 2=n 2) : m=n := by
  obtain ⟨k,l,u⟩:=g.positive
  exact Central.pin p q k l u ((forced p g).resolve_left fun w=>z w.1.2)
    ((forced q f).resolve_left fun w=>z (r.trans (w.1.2.trans s.symm)))
    (.inr rfl) (.inl rfl) s r

end LineBalance
