module

public import Axis.Rank

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


namespace Full
variable (u : Full D m b z)
include u

theorem solve (p : All i j k l) (h : b i≠b j) : Linear D (z k) (z l) (z i) := by
  let a (r : Label) := m r*(b r-b j)
  have c (r : Label) : a r ∈ still D :=
    (still D).mul_mem (u.mass _) ((still D).sub_mem (u.fixed _) (u.fixed _))
  have n : a i≠0 := mul_ne_zero (u.nz i) (sub_ne_zero.mpr h)
  have g : ∑ r,a r*z r=0 := by
    have e (r : Label) : a r*z r=m r*b r*z r-b j*(m r*z r) := by unfold a;ring
    simp only [e,sum_sub_distrib,←mul_sum,u.mean,u.orth,mul_zero,sub_zero]
  rw [p.sum,show a j=0 by unfold a;ring,zero_mul,zero_add] at g
  refine ⟨_,(still D).div_mem ((still D).neg_mem (c k)) (c i),
    _,(still D).div_mem ((still D).neg_mem (c l)) (c i),?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff n]
  linear_combination g

theorem two {S : Finset Edge} (h : b i≠b j) :
    RankTwo D S (X b z) := by
  have d : i≠j := fun e => h (congrArg b e)
  obtain ⟨k,l,p⟩ := All.extend d
  have a (r : Label) : Linear D (z k) (z l) (z r) := by
    rcases p.cases r with rfl|rfl|rfl|rfl
    · exact u.solve p h
    · exact u.solve p.first h.symm
    · exact Linear.left
    exact Linear.right
  have t (e : Edge) : Linear D (z k) (z l) (X b z e) :=
    ((a _).sub (a _)).div ((still D).sub_mem (u.fixed _) (u.fixed _))
  exact fun r _ s _ m z _ => (t r).change (t s) m (t z)
end Full
end Axis
