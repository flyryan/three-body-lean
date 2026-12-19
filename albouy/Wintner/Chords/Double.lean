module

public import Chords.Profile

/-! Two bodies on a parallel line fix the acceleration difference there. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

structure Double (x y : ι→F) (r : F) (a b : ι) : Prop where
  same : slope x y r a=slope x y r b
  only : ∀ i,slope x y r i=slope x y r a → i=a ∨ i=b

variable [Fintype ι]
namespace Double

omit [Fintype ι] [LinearOrder F] [IsStrictOrderedRing F] in
theorem flip (g : Double x y r a b) : Double x y r b a where
  same := g.same.symm
  only i h := (g.only i (h.trans g.same.symm)).symm

theorem force (g : Double x y r a b) (m : ι→F) :
    load m x y r a=m b*kick (x b-x a) := by
  rw [load,sum_eq_single b]
  · rw [part,ite_eq_left g.same.symm]
  · intro i _ h
    by_cases f : slope x y r i=slope x y r a
    · rw [(g.only i f).resolve_right h,part_self,mul_zero]
    rw [part,ite_eq_right f,mul_zero]
  exact fun e => False.elim (e (mem_univ b))

theorem change (g : Double x y r a b) (m : ι→F) :
    load m x y r b-load m x y r a= -(m a+m b)*kick (x b-x a) := by
  rw [g.force,g.flip.force,←neg_sub (x b) (x a),kick_neg]
  ring

end Double

def Fixed (g x y : ι→F) (r u : F) :=
  ∀ i j,slope x y r i=slope x y r j → g j-g i= -u * (x j-x i)

variable [Roots F]

theorem Wedge.fixed (p : Wedge D q a b c x y) (S : SystemOn D q m)
    (s : r∈still D) :
    ∃ u,Fixed (load m x y r) x y r u := by
  obtain ⟨k,l,h⟩ := p.profile S s
  refine ⟨r*l-k,fun i j eq => ?_⟩
  rw [h j,h i]
  rw [slope,slope] at eq
  linear_combination -l*eq

end Chords
