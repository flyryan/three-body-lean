import SpaceGravityCubic

/-! First readings for the Newtonian force matrix, allowing arbitrary positive mass ratios. -/
namespace Three.SpaceGravity
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceLead RatioForces
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


variable (p₀ : Parameters H k u v L) (g : Clock H s) (m₀ : u+v≠0)
include p₀ g m₀

omit [CharZero E] in
lemma off :
    Lead g (eta L s) (scaled s (u+v) (bb v L s+ee u L s)) (lead u v L/(u+v)) 0 ∧
    Lead g (eta L s) (scaled s (u+v) (bb v L s-ee u L s)) ((v*L-u/L)/(u+v)) 0 := by
  have n:=p₀.nz
  have i:=g.nz
  have r:H (u+v)=0:=by rw [g.law.add,p₀.first,p₀.second,zero_add]
  have t:H (v*L)=0:=by rw [prodD g.law,p₀.second,p₀.ratio];ring
  have b:=quotient g p₀.first p₀.ratio n
  have l:H (L^2)=0:=by rw [pow_two,prodD g.law,p₀.ratio];ring
  have h:=quotient g p₀.second l (pow_ne_zero 2 n)
  refine ⟨cubic (b:=(-v/L^2-u/L)/(u+v)) g (quotient g ?_ r m₀)
      (quotient g ?_ r m₀) p₀.ratio n ?_,
    cubic (b:=(-v/L^2+u/L)/(u+v)) g (quotient g ?_ r m₀)
      (quotient g ?_ r m₀) p₀.ratio n ?_⟩
  · rw [lead,g.law.add,t,b,zero_add]
  · rw [neg_div,g.law.sub,g.law.neg,h,b];ring
  · rw [scaled,bb,ee,lead]
    field_simp
    ring
  · rw [g.law.sub,t,b,sub_self]
  · rw [neg_div,g.law.add,g.law.neg,h,b];ring
  · rw [scaled,bb,ee]
    field_simp
    ring

lemma diagonal :
    at0 g (scaled s (u+v) (aa k u v s+dd k u v L s)) (-1) ∧
    Lead g (eta L s) (scaled s (u+v) (aa k u v s-dd k u v L s)) ((u-v)/(u+v)) 0 := by
  have n:=p₀.nz
  have i:=g.nz
  have r:H (u+v)=0:=by rw [g.law.add,p₀.first,p₀.second,zero_add]
  have o:H (L^3)=0:=by rw [powerD g.law,p₀.ratio];ring
  have b:=quotient g (show H (k+v)=0 by rw [g.law.add,p₀.common,p₀.second,zero_add]) o
    (pow_ne_zero 3 n)
  constructor
  · obtain ⟨a,_,_,d⟩:=p₀.rows g
    rw [scaled,mul_add]
    convert (a.add d).div (at0.const g r) m₀ using 1
    rw [eq_div_iff m₀]
    ring
  apply cubic (b:=(-(k+u)+(k+v)/L^3)/(u+v)) g (quotient g ?_ r m₀)
    (quotient g ?_ r m₀) p₀.ratio n
  · rw [scaled,aa,dd]
    field_simp
    ring
  · rw [g.law.sub,p₀.first,p₀.second,sub_self]
  · rw [g.law.add,g.law.neg,g.law.add,p₀.common,p₀.first,b];ring

end
end Three.SpaceGravity
