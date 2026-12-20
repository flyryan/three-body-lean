module

public import LineCensus.Motion

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

open MassCount
variable {m : Label→ℝ} {G : ℝ} {S : Finset ℝ}

lemma index_iff : m∈(patterns S).image assign ↔ (∀ i,m i∈S) ∧ Paired m := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k,x,y⟩,a,rfl⟩
    obtain ⟨hx,hy,-⟩:=in_patterns.mp a
    constructor
    · intro i
      refine Fin.cases hx (fun j=>?_) i
      simp only [assign,Fin.cons_succ]
      split <;> assumption
    fin_cases k
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)
  rintro ⟨p,⟨a,b⟩|⟨a,b⟩|⟨a,b⟩⟩
  · refine ⟨(0,m 0,m 2),in_patterns.mpr ⟨p _,p _,fun _=>rfl⟩,?_⟩
    funext i
    fin_cases i
    exacts [rfl,a,rfl,b]
  · by_cases e : m 0=m 1
    · refine ⟨(0,m 0,m 2),in_patterns.mpr ⟨p _,p _,fun _=>rfl⟩,?_⟩
      funext i
      fin_cases i
      exacts [rfl,e,rfl,a.symm.trans (e.trans b)]
    refine ⟨(1,m 0,m 1),in_patterns.mpr ⟨p _,p _,fun h=>(e h).elim⟩,?_⟩
    funext i
    fin_cases i
    exacts [rfl,rfl,a,b]
  by_cases e : m 0=m 1
  · refine ⟨(0,m 0,m 2),in_patterns.mpr ⟨p _,p _,fun _=>rfl⟩,?_⟩
    funext i
    fin_cases i
    exacts [rfl,e,rfl,b.symm.trans (e.symm.trans a)]
  refine ⟨(2,m 0,m 1),in_patterns.mpr ⟨p _,p _,fun h=>(e h).elim⟩,?_⟩
  funext i
  fin_cases i
  exacts [rfl,rfl,b,a]

/-- Exact count with replacement for the noncentral collinear question. -/
theorem census (g : 0<G) (S : Finset ℝ) (h : ∀ x∈S,0<x) :
    ((LineOpen.cube S).filter (Turns G)).card = 3*S.card^2-2*S.card := by
  have w : (LineOpen.cube S).filter (Turns G)=(patterns S).image assign := by
    ext m
    rw [index_iff,Finset.mem_filter,LineOpen.cube,Fintype.mem_piFinset]
    exact and_congr_right fun p=>characterized g (fun i=>h _ (p i))
  rw [w,Finset.card_image_iff.mpr (MassCount.injective S),MassCount.count]

end LineCensus
