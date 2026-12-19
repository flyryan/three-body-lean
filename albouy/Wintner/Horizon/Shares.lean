module

public import Horizon.TwoEdges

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

def stretch (u : Row Label ℝ) (y : V ℝ) (p : Axis.Edge) :=
  len (u p.2-u p.1)/|jump y p.1 p.2|

namespace Marks
variable (h : Marks m u x y z k) (v : mixed g)
include h v

lemma stretch_pos (a : p∈cluster m u g) : 0<stretch u y p :=
  div_pos (len_pos (sub_ne_zero.mpr (h.apart _ _ (member.mp a).1.ne')))
    (abs_pos.mpr (h.nonzero v a).1)

lemma stretch_sq (a : p∈cluster m u g) :
    stretch u y p^2=slant y x p^2+1 := by
  have w := pow_ne_zero 2 (h.nonzero v a).1
  rw [stretch,slant,div_pow,sq_abs,h.length,add_div,div_self w,div_pow]

lemma same_stretch (a : p∈cluster m u g) (d : q∈cluster m u g) (e : q≠p) :
    stretch u y q=stretch u y p := by
  have w := h.stretch_pos v a
  have t := h.stretch_pos v d
  have l : stretch u y q^2=stretch u y p^2 := by
    rw [h.stretch_sq v a,h.stretch_sq v d,h.slant_ratio v (member.mp d).2,
      h.slant_ratio v (member.mp a).2,h.opposed v a d e,mul_neg,neg_sq]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp l).resolve_right (by linarith)

lemma normalized (a : p∈cluster m u g) :
    portion m u g y z p=cost m y p*slant y z p/(stretch u y p)^3 := by
  have n := len_pos (sub_ne_zero.mpr (h.apart _ _ (member.mp a).1.ne'))
  have d := (h.nonzero v a).1
  have w := (abs_pos.mpr d).ne'
  rw [portion,interaction,groupK,ite_eq_left (member.mp a).2,grav,cost,slant,stretch]
  field_simp
  rw [sq_abs]

lemma equal_cost (a : p∈cluster m u g) (d : q∈cluster m u g) (e : q≠p) :
    cost m y p=cost m y q := by
  obtain ⟨r,f,w,c⟩ := h.twin v a
  have l : q=r := h.one v d f ((h.opposed v a d e).trans (h.opposed v a f w).symm)
  subst r
  have t := h.balance v a
  rw [c,sum_insert (by simpa using Ne.symm e),sum_singleton,h.normalized v a,h.normalized v d,
    h.same_stretch v a d e,h.opposed v a d e,mul_neg,neg_div,←sub_eq_add_neg,
    ←sub_div,←sub_mul] at t
  have u := (h.stretch_pos v a).ne'
  have j : slant y z p≠0 := div_ne_zero (h.nonzero v a).2 (h.nonzero v a).1
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    ((div_eq_zero_iff.mp t).resolve_right (pow_ne_zero _ u))).resolve_right j)
end Marks

end Horizon
