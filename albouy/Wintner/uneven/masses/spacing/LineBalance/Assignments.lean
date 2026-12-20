module

public import LineBalance.Disparity

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

variable {S : Finset ℝ}

def choices (S : Finset ℝ) (a b c : ℝ) : Finset (Label→ℝ) :=
  (LineOpen.cube S).filter fun m=>OptionAt m a b c

def matched (S : Finset ℝ) : Finset (Label→ℝ) :=
  (S ×ˢ S).image fun v=>![v.1,v.2,v.2,v.1]

lemma picked : m∈choices S a b c ↔ (∀ i,m i∈S) ∧ OptionAt m a b c := by
  rw [choices,Finset.mem_filter,LineOpen.cube,Fintype.mem_piFinset]

lemma in_matched : m ∈ matched S ↔ (∀ i,m i∈S) ∧ PairedOrder m := by
  rw [matched,Finset.mem_image]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    obtain ⟨u,v⟩:=Finset.mem_product.mp h
    refine ⟨?_,rfl,rfl⟩
    intro i
    fin_cases i
    exacts [u,v,v,u]
  rintro ⟨w,k,y⟩
  refine ⟨(m 0,m 1),Finset.mem_product.mpr ⟨w _,w _⟩,?_⟩
  funext i
  fin_cases i
  exacts [rfl,rfl,y,k]

lemma matched_card (S : Finset ℝ) : (matched S).card=S.card^2 := by
  rw [matched,Finset.card_image_iff.mpr,Finset.card_product,sq]
  rintro ⟨x,y⟩ _ ⟨z,t⟩ _ e
  exact Prod.ext (congrFun e 0) (congrFun e 1)

lemma positive (h : ∀ x∈S,0<x) (k : m∈choices S a b c) : ∀ i,0<m i :=
  fun i=>h _ ((picked.mp k).1 i)

theorem contained (x : 0<a) (y : 0<b) (h : ∀ x∈S,0<x) :
    matched S ⊆ choices S a b a := by
  intro m k
  obtain ⟨i,p⟩:=in_matched.mp k
  exact picked.mpr ⟨i,(all_gaps (fun j=>h _ (i j)) p).mpr ⟨x,y,rfl⟩⟩

lemma inner_neq (h : ∀ x∈S,0<x) (k : m∈choices S a b a) (n : m∉matched S) :
    m 1≠m 2 := by
  intro e
  obtain ⟨i,u⟩:=picked.mp k
  exact n (in_matched.mpr ⟨i,(middle_pair (positive h k) u).mp e,e⟩)

theorem asym_upper (h : ∀ x∈S,0<x) (r : a≠c) :
    (choices S a b c).card ≤ S.card^2 := by
  rw [sq,←Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun m=>(m 0,m 1))
  · intro m k
    exact Finset.mem_product.mpr ⟨(picked.mp k).1 _,(picked.mp k).1 _⟩
  intro m u n v e
  exact left_two (positive h u) (positive h v) (picked.mp u).2 (picked.mp v).2 r
    (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem upper (x : 0<a) (y : 0<b) (h : ∀ x∈S,0<x) :
    S.card^2 ≤ (choices S a b a).card ∧ (choices S a b a).card ≤ S.card^2+S.card*(S.card-1) := by
  have j : (choices S a b a \ matched S).card ≤ S.offDiag.card := by
    apply Finset.card_le_card_of_injOn (fun m=>(m 1,m 2))
    · intro m k
      obtain ⟨u,v⟩:=Finset.mem_sdiff.mp k
      exact Finset.mem_offDiag.mpr ⟨(picked.mp u).1 _,(picked.mp u).1 _,inner_neq h u v⟩
    intro m r n s e
    obtain ⟨u,l⟩:=Finset.mem_sdiff.mp r
    obtain ⟨v,_⟩:=Finset.mem_sdiff.mp s
    exact middle (positive h u) (positive h v) (picked.mp u).2 (picked.mp v).2
      (inner_neq h u l) (congrArg Prod.fst e) (congrArg Prod.snd e)
  have d:=contained x y h
  have l:=Finset.card_le_card d
  rw [Finset.card_sdiff_of_subset d,matched_card,Finset.offDiag_card] at j
  rw [matched_card] at l
  rw [Nat.mul_sub,Nat.mul_one]
  omega

end LineBalance
