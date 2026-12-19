module

public import Axis.Cubic

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

theorem unit_nz (h : v x = 1) : x ≠ 0 := v.pos_iff.mp (h.symm ▸ zero_lt_one)

theorem plus_or_minus (a : v (x^2-1)<1) : v (x-1)<1 ∨ v (-x-1)<1 := by
  by_contra! f
  rw [show -x-1=-(x+1) by ring,v.map_neg] at f
  rw [show x^2-1=(x-1)*(x+1) by ring,map_mul] at a
  exact a.not_ge (one_le_mul_of_one_le_of_one_le f.1 f.2)

def branch (v : Valuation E Γ) (x : E) : E :=
  Classical.epsilon fun y => y^2=x ∧ v (y-1)<1

theorem choose_branch [IsAlgClosed E] (a : v (x-1)<1) :
    (branch v x)^2=x ∧ v (branch v x-1)<1 := by
  refine Classical.epsilon_spec (p:=fun y => y^2=x ∧ v (y-1)<1) ?_
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x zero_lt_two
  rcases plus_or_minus (by rwa [hz] : v (z^2-1)<1) with b|b
  · exact ⟨_,hz,b⟩
  exact ⟨-z,(neg_sq _).trans hz,b⟩

variable [CharZero E]

theorem root_error (h : Zone v B) (b : v (x-1)<1) :
    v (x-1) = v (x^2-1) := by
  have plus := plus_unit h b (x:=x) (y:=1) (by simp)
  rw [show x^2-1=(x-1)*(x+1) by ring,map_mul,plus,mul_one]

theorem branch_eq [IsAlgClosed E] (h : Zone v B) (b : v (y-1)<1) (e : y^2=x) :
    y = branch v x := by
  obtain ⟨f,c⟩ := choose_branch (v:=v) (x:=x) (by rwa [←e,←root_error h b])
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_comm,←sq_sub_sq,e,f,sub_self] :
    (y-branch v x)*(y+branch v x)=0)).resolve_right (unit_nz (plus_unit h b c)))

theorem branch_error [IsAlgClosed E] (h : Zone v B) (a : v (x-1)≤r) (l : r<1) :
    Approx v r (branch v x) 1 := by
  obtain ⟨e,c⟩ := choose_branch (a.trans_lt l)
  apply Approx.of_error _ l bone
  rwa [root_error h c,e]

omit [CharZero E] in
theorem near_inv_cube (a : v (x-1)<1) :
    v (x⁻¹ ^ 3-1)<1 := by
  have k := Approx.of_error (v:=v) (x:=x) (y:=1) le_rfl a bone
  have m := ((k.inv a (map_one v)).pow 3).error.trans_lt a
  simpa only [inv_one,one_pow] using m
end Axis
