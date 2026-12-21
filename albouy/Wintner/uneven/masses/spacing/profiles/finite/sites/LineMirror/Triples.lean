module

public import LineMirror.Rows

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open LineCensus
variable {p : Eqn} {N : ℕ}

abbrev Gap := ℝ × ℝ × ℝ

/-- A gap list is counted once, even if many mass choices work. -/
def triples (A B C : Finset ℝ) :=
  (A ×ˢ B ×ˢ C).filter (fun v=>demanded v.1 v.2.1 v.2.2)

def shorter (A B C : Finset ℝ) :=
  (A ×ˢ B ×ˢ C).filter (fun v=>v.1≤v.2.2 ∧ demanded v.1 v.2.1 v.2.2)

lemma short_bound (s : Safe p) (k : Barrier p) (h : Few p N)
    (A B C : Finset ℝ) (t : ∀ a∈A,0<a) :
    (shorter A B C).card ≤ A.card*(N*(B.card+C.card)) := by
  let f (a b : ℝ):=(line C a b).image fun c=>(a,b,c)
  have sub : shorter A B C ⊆ A.biUnion (fun a=>B.biUnion (f a)) := by
    rintro ⟨a,b,c⟩ e
    obtain ⟨v,u⟩:=Finset.mem_filter.mp e
    obtain ⟨v,w⟩:=Finset.mem_product.mp v
    obtain ⟨w,y⟩:=Finset.mem_product.mp w
    exact Finset.mem_biUnion.mpr ⟨a,v,Finset.mem_biUnion.mpr
      ⟨b,w,Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨y,u⟩,rfl⟩⟩⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _a∈A,N*(B.card+C.card) := by
      apply Finset.sum_le_sum
      intro a e
      apply Finset.card_biUnion_le.trans
      exact le_trans (Finset.sum_le_sum fun b _=>Finset.card_image_le) (lines s k h (t a e) B C)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul]

def swap (w : Gap) : Gap := (w.2.2,w.2.1,w.1)

lemma split_sides (A B C : Finset ℝ) :
    triples A B C ⊆ shorter A B C ∪ (shorter C B A).image swap := by
  rintro ⟨a,b,c⟩ e
  obtain ⟨v,m,k⟩:=Finset.mem_filter.mp e
  apply Finset.mem_union.mpr
  rcases le_total a c with d|d
  · exact .inl (Finset.mem_filter.mpr ⟨v,d,m,k⟩)
  obtain ⟨u,t⟩:=Finset.mem_product.mp v
  obtain ⟨q,r⟩:=Finset.mem_product.mp t
  exact .inr (Finset.mem_image.mpr ⟨(c,b,a), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨r,Finset.mem_product.mpr ⟨q,u⟩⟩,d,_,reverse k⟩,rfl⟩)

theorem distinct_lists :
    ∃ L : ℕ, ∀ A B C : Finset ℝ, (∀ x∈A,0<x) → (∀ x∈C,0<x) →
      (triples A B C).card ≤ L*(A.card*B.card+B.card*C.card+2*A.card*C.card) := by
  obtain ⟨p,s,k⟩:=barrier
  obtain ⟨N,h⟩:=few p
  refine ⟨N,fun A B C t u=>?_⟩
  apply (Finset.card_le_card (split_sides A B C)).trans
  apply (Finset.card_union_le _ _).trans
  exact (Nat.add_le_add (short_bound s k h A B C t)
    (Finset.card_image_le.trans (short_bound s k h C B A u))).trans (le_of_eq (by ring))

end

end LineMirror
