module

public import Horizon.Ratios

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

variable {p q : Axis.Edge}
open scoped Classical

def cluster (m : Label→ℝ) (u : Row Label ℝ) (g : Profile) :=
  Axis.pairs.filter fun p => chart m u p.1 p.2=g

lemma member : p∈cluster m u g ↔ p.1<p.2 ∧ chart m u p.1 p.2=g := by
  simp only [cluster,Axis.pairs,mem_filter,Finset.mem_univ,true_and]

namespace Marks
variable (h : Marks m u x y z k) (v : mixed g)
include h v

lemma nonzero (a : p∈cluster m u g) : jump y p.1 p.2≠0 ∧ jump z p.1 p.2≠0 :=
  (h.straddle _ _).mp (by rwa [(member.mp a).2])

lemma key (C : Clock) (a : p∈cluster m u g) : p ∈ Axis.activeSet (fixedB C m y) :=
  Axis.belongs.mpr ⟨(member.mp a).1,(fixed_ne _ _).mpr (h.nonzero v a).1⟩

lemma one (a : p∈cluster m u g) (d : q∈cluster m u g)
    (b : slant y z p=slant y z q) : p=q := by
  obtain ⟨C,_⟩ := Clock.exists_at 0
  apply (h.axis C).projected (h.key v C a) (h.key v C d)
  rw [proj_line,proj_line,h.slant_ratio v (member.mp a).2,h.slant_ratio v (member.mp d).2,b]

lemma opposed (a : p∈cluster m u g) (d : q∈cluster m u g) (e : q≠p) :
    slant y z q= -slant y z p :=
  (h.signed v (member.mp d).2 (member.mp a).2).resolve_left (fun l => e (h.one v d a l))

lemma balance (a : p∈cluster m u g) :
    ∑ f∈cluster m u g, portion m u g y z f=0 := by
  rw [cluster,sum_filter]
  obtain ⟨_,g0⟩ := member.mp a
  subst g
  refine Eq.trans (sum_congr rfl ?_) (h.zero _ _ v)
  intro f _
  split
  · rfl
  · next w => simp [portion,interaction,groupK,w]

lemma twin (a : p∈cluster m u g) :
    ∃ q∈cluster m u g, q≠p ∧ cluster m u g={p,q} := by
  obtain ⟨q,d,e⟩ : ∃ q∈cluster m u g,q≠p := by
    by_contra! h0
    have b : cluster m u g={p} := eq_singleton_iff_unique_mem.mpr ⟨a,h0⟩
    have w := h.balance v a
    rw [b,sum_singleton] at w
    obtain ⟨_,g0⟩ := member.mp a
    subst g
    exact h.portion_ne v w
  refine ⟨q,d,e,?_⟩
  ext f
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro u
    by_cases b : f=p
    · exact Or.inl b
    exact Or.inr (h.one v u d ((h.opposed v a u b).trans (h.opposed v a d e).symm))
  rintro (rfl|rfl)
  · exact a
  · exact d
end Marks

end Horizon
