module

public import LineBalance.Sign

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

lemma core {i j : Label} (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (g : OptionAt m a b c) (f : OptionAt n a b c)
    (o : EIndex i) (l : OIndex j) (z : m i≠m j) (r : m i=n i) (s : m j=n j)
    (pair : ∀ u, PairedOrder u→u i=u j) : m=n := by
  obtain ⟨x,y,h⟩:=g.positive
  apply Central.pin p q x y h _ _ o l r s
  · exact (forced p g).resolve_left (fun w=>z (pair _ w.1))
  exact (forced q f).resolve_left (fun w=>z (r.trans ((pair _ w.1).trans s.symm)))

theorem same_inner (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (g : OptionAt m a b c) (f : OptionAt n a b c)
    (r : m 1=n 1) (s : m 2=n 2) :
    m=n ∨ a=c ∧ PairedOrder m ∧ PairedOrder n := by
  by_cases h : a=c
  · subst c
    by_cases v : m 1=m 2
    · have w:=r.symm.trans (v.trans s)
      exact .inr ⟨rfl,⟨(middle_pair p g).mp v,v⟩,⟨(middle_pair q f).mp w,w⟩⟩
    exact .inl (middle p q g f v r s)
  obtain ⟨x,y,t⟩:=g.positive
  exact .inl (Central.pin p q x y t ((forced p g).resolve_left fun w=>h w.2)
    ((forced q f).resolve_left fun w=>h w.2) (.inr rfl) (.inl rfl) s r)

theorem same_outer (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (g : OptionAt m a b c) (f : OptionAt n a b c)
    (r : m 0=n 0) (s : m 3=n 3) :
    m=n ∨ a=c ∧ PairedOrder m ∧ PairedOrder n := by
  by_cases h : a=c
  · subst c
    by_cases v : m 0=m 3
    · have w:=r.symm.trans (v.trans s)
      exact .inr ⟨rfl,⟨v,(middle_pair p g).mpr v⟩,⟨w,(middle_pair q f).mpr w⟩⟩
    exact .inl (core p q g f (.inl rfl) (.inr rfl) v r s fun _ u=>u.1)
  obtain ⟨x,y,t⟩:=g.positive
  exact .inl (Central.pin p q x y t ((forced p g).resolve_left fun w=>h w.2)
    ((forced q f).resolve_left fun w=>h w.2) (.inl rfl) (.inr rfl) r s)

theorem fourth {i : Label} (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (g : OptionAt m a b c) (f : OptionAt n a b c) (w : ∀ j,j≠i→m j=n j) : m=n := by
  have u : m=n ∨ a=c ∧ PairedOrder m ∧ PairedOrder n := by
    fin_cases i
    · exact same_inner p q g f (w _ (by decide)) (w _ (by decide))
    · exact same_outer p q g f (w _ (by decide)) (w _ (by decide))
    · exact same_outer p q g f (w _ (by decide)) (w _ (by decide))
    · exact same_inner p q g f (w _ (by decide)) (w _ (by decide))
  rcases u with v|⟨_,x,y⟩
  · exact v
  funext j
  by_cases e : j=i
  · subst j
    have r:=EqualStep.pair_iff.mpr x
    have s:=EqualStep.pair_iff.mpr y
    exact (r i).symm.trans ((w _ (show EqualStep.flip i≠i by fin_cases i <;> decide)).trans (s i))
  exact w j e

end LineBalance
