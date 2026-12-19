module

public import Axis.Least

/-! A coordinate choice along two equally small denominators. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


structure Base (v : Valuation E Γ) (B : Subfield E) (r : Γ) (x y t w a b : E) : Prop where
  vr : v t=r
  tiny : v w < 1
  m : a∈B
  n : b∈B
  first : x = t*(1+a*w)
  second : y = t*(b+w)
  modes : (a=0 ∧ b=1 ∧ w≠0) ∨ a=1

theorem directions (h : Zone v B) (u : v x=r) (d : 0<r) (e : v y=r) (w : x≠y) :
    ∃ t z a b : E, Base v B r x y t z a b := by
  have n := v.pos_iff.mp (u.symm ▸ d)
  have V : v (y/x) = 1 := by rw [map_div₀,e,u,div_self d.ne']
  obtain ⟨b,hb,c⟩ := h.hit V.le
  by_cases b₁ : b=1
  · subst b
    refine ⟨x,y/x-1,0,1,u,c,B.zero_mem,B.one_mem,by ring,?_,Or.inl ⟨rfl,rfl,?_⟩⟩
    · rw [add_sub_cancel, mul_div_cancel₀ _ n]
    · exact fun f => w ((div_eq_one_iff_eq n).mp (sub_eq_zero.mp f)).symm
  let t := (y-x)/(b-1)
  have N := h.fixed (B.sub_mem hb B.one_mem) (sub_ne_zero.mpr b₁)
  have l : v (t/x-1)<1 := by
    have f : t/x-1=(y/x-b)/(b-1) := by unfold t;field_simp [sub_ne_zero.mpr b₁];ring
    rwa [f,map_div₀,N,div_one]
  have p := same l (map_one v)
  have l' : v (x/t-1)<1 := by
    have q := ((Approx.of_error le_rfl l bone).inv l (map_one v)).error.trans_lt l
    simpa only [inv_div,inv_one] using q
  rw [map_div₀,u,div_eq_one_iff_eq d.ne'] at p
  have n' := v.pos_iff.mp (p.symm ▸ d)
  refine ⟨t,x/t-1,1,b,p,l',B.one_mem,hb,?_,?_,Or.inr rfl⟩
  · rw [one_mul,add_sub_cancel,mul_div_cancel₀ _ n']
  · have eq : t*(b-1)=y-x := div_mul_cancel₀ _ (sub_ne_zero.mpr b₁)
    rw [mul_add,mul_sub,mul_div_cancel₀ _ n']
    linear_combination -eq

variable [CharZero E]
theorem active_sign (h : Zone v B) (a : v z<1) (e : z^2=1-x^2) :
    ∃ s∈B, ∃ u : E, s^2=1 ∧ x=s*(1+u) ∧ v u=v z^2 := by
  have t : v (x^2-1)<1 := by
    rw [v.map_sub_swap,←e,map_pow]
    have m := weaker a.le (by decide : 1≤2)
    rw [pow_one] at m
    exact m.trans_lt a
  rcases plus_or_minus t with m|m
  · refine ⟨1,B.one_mem,x-1,one_pow _,by ring,?_⟩
    rw [root_error h m,v.map_sub_swap,←e,map_pow]
  refine ⟨-1,B.neg_mem B.one_mem,-x-1,by ring,by ring,?_⟩
  rw [root_error h m,neg_sq,v.map_sub_swap,←e,map_pow]
end Axis
