module

public import LineBalance.Assignments

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

variable {S : Finset ℝ}

lemma extremes (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (g : OptionAt m a b c) (f : OptionAt n a b c)
    (lm : ∀ i,m 0≤m i) (um : ∀ i,n i≤n 0)
    (l₁ : m 1=m 0) (u₁ : n 1=n 0) : a=c := by
  by_contra h
  obtain ⟨κ,k⟩:=(forced p g).resolve_left (fun w=>h w.2)
  obtain ⟨ρ,s⟩:=(forced q f).resolve_left (fun w=>h w.2)
  obtain ⟨x,y,z⟩:=g.positive
  have t:=increasing x y z
  have w := k.positive p t.injective
  have v := s.positive q t.injective
  have e: delta m n κ ρ=0 := by
    rcases scaled_gap t k s with r|r|r
    · exact r
    · obtain ⟨a₀,a₁⟩:=r.signs (i:=0) (j:=1) (.inl rfl) (.inl rfl)
      simp only [delta,l₁,u₁] at a₀ a₁
      exact (a₁.not_ge a₀.le).elim
    obtain ⟨a₀,a₁⟩:=r.signs (i:=0) (j:=1) (.inl rfl) (.inl rfl)
    simp only [delta,l₁,u₁] at a₀ a₁
    exact (a₁.not_ge a₀.le).elim
  have d (i : Label) : ρ*m i=κ*n i:=sub_eq_zero.mp (congrFun e i)
  have r (i : Label) : m i=m 0:=by
    apply le_antisymm _ (lm _)
    rw [←mul_le_mul_iff_right₀ v,d,d]
    exact mul_le_mul_of_nonneg_left (um i) w.le
  have u:=reversal p t k ⟨(r 3).symm,(r 1).trans (r 2).symm⟩ 2 3
  change a-0=(a+b+c)-(a+b) at u
  exact h (by linarith)

lemma saturate (h : ∀ x∈S,0<x) (r : a≠c)
    (k : S.card^2 ≤ (choices S a b c).card) (x : ℝ) (v : x∈S) :
    ∃ m∈choices S a b c, m 0=x ∧ m 1=x := by
  let proj:=fun m:Label→ℝ=>(m 0,m 1)
  have e : (choices S a b c).image proj = S ×ˢ S := by
    apply Finset.eq_of_subset_of_card_le
    · intro w f
      obtain ⟨m,i,rfl⟩:=Finset.mem_image.mp f
      exact Finset.mem_product.mpr ⟨(picked.mp i).1 _,(picked.mp i).1 _⟩
    rw [Finset.card_product,←sq,Finset.card_image_iff.mpr]
    · exact k
    intro m u n t b
    exact left_two (positive h u) (positive h t) (picked.mp u).2 (picked.mp t).2 r
      (congrArg Prod.fst b) (congrArg Prod.snd b)
  have i : (x,x)∈(choices S a b c).image proj:=by
    rw [e]
    exact Finset.mem_product.mpr ⟨v,v⟩
  obtain ⟨m,u,b⟩:=Finset.mem_image.mp i
  exact ⟨m,u,Prod.mk.inj b⟩

/-- The mass-count threshold detects reflection of the velocity gaps using
only a finite set of admissible masses. -/
theorem threshold (x : 0<a) (y : 0<b) (h : ∀ x∈S,0<x) (p : S.Nonempty) :
    S.card^2 ≤ (choices S a b c).card ↔ a=c := by
  constructor
  · intro k
    by_contra r
    obtain ⟨m,u,l,f⟩:=saturate h r k _ (S.min'_mem p)
    obtain ⟨n,w,b,v⟩:=saturate h r k _ (S.max'_mem p)
    apply r
    apply extremes (positive h u) (positive h w) (picked.mp u).2 (picked.mp w).2
      _ _ (f.trans l.symm) (v.trans b.symm)
    · intro i
      rw [l]
      exact S.min'_le _ ((picked.mp u).1 i)
    intro i
    rw [b]
    exact S.le_max' _ ((picked.mp w).1 i)
  rintro rfl
  exact (upper x y h).1

end LineBalance
