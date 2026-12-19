module

public import Horizon.Shares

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

lemma Marks.opposite (h : Marks m u x y z k) (v : mixed g)
    (a : p∈cluster m u g) (d : q∈cluster m u g) (e : q≠p) (C : Clock) :
    Axis.Mate (C.embed ∘ m) (fixedB C m y) (sweep C m x z) p.1 p.2 q.1 q.2 := by
  refine ⟨(fixed_ne _ _).mpr (h.nonzero v a).1,(fixed_ne _ _).mpr (h.nonzero v d).1,?_,?_⟩
  · change Axis.X (fixedB C m y) (sweep C m x z) p +
      Axis.X (fixedB C m y) (sweep C m x z) q=0
    rw [proj_line,proj_line,h.slant_ratio v (member.mp d).2,h.slant_ratio v (member.mp a).2,
      h.opposed v a d e,mul_neg,line,line,map_neg,map_neg]
    ring
  change Axis.Wt (C.embed ∘ m) (fixedB C m y) p = Axis.Wt (C.embed ∘ m) (fixedB C m y) q
  rw [read_cost,read_cost,h.equal_cost v a d e]

theorem Marks.matched (h : Marks m u x y z k) (C : Clock) :
    Axis.Matched C.tick (C.embed ∘ m) (fixedB C m y) (sweep C m x z) := by
  have t (i j : Label) (l : i<j)
      (v : Axis.Moving C.tick (fixedB C m y) (sweep C m x z) i j) :
      ∃ f e, Axis.Mate (C.embed ∘ m) (fixedB C m y) (sweep C m x z) i j f e ∧
         ¬(i=f ∧ j=e) ∧ ¬(i=e ∧ j=f) := by
    have w := (h.straddle i j).mpr ((changes C m).mp v)
    have p : (i,j) ∈ cluster m u (chart m u i j) := member.mpr ⟨l,rfl⟩
    obtain ⟨⟨f,e⟩,a,d,_⟩ := h.twin w p
    refine ⟨f,e,h.opposite w p a d C,?_,?_⟩
    · rintro ⟨rfl,rfl⟩;exact d rfl
    · rintro ⟨rfl,rfl⟩;exact l.not_gt (member.mp a).1
  intro i j w
  have ne : i≠j := fun e => w.1 (congrArg (fixedB C m y) e)
  rcases lt_or_gt_of_ne ne with a|a
  · exact t _ _ a w
  obtain ⟨f,e,p,r,d⟩ := t _ _ a w.rev
  exact ⟨f,e,p.swap,fun q => d q.symm,fun q => r q.symm⟩

lemma Marks.image (h : Marks m u x y z k) (C : Clock) :
    Axis.Turn (C.embed ∘ m) (fixedB C m y) (sweep C m x z) ∨
    Axis.Mirror (C.embed ∘ m) (fixedB C m y) (sweep C m x z) := by
  obtain ⟨i,j,_,e⟩ := h.active
  exact (h.axis C).symmetry (fun a => by simpa using ordered C (h.mass a))
    (h.matched C) ((changes C m).mpr ((h.straddle i j).mp e))

end Horizon
