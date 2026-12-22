import SpaceMatchConstruct

/-! Construct the eight auxiliary coefficients and their regular readings simultaneously. -/
namespace Three.SpaceMatch
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceLead
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


theorem choose (b : Start g₀ η c A C M N n c₀ A₀ C₀) :
    ∃ α β γ θ K L f q,Coeff H c η A C M N α β γ θ K L f q ∧ Match g₀ n α β γ θ K L f q := by
  let f:=(N+C*c)/(2*A)
  let q:=shift H η c A C N
  obtain ⟨r,t,w⟩:=spin b
  have u:=(b.plus.read b.toStep).ne b.sum
  have d:2*A≠0:=mul_ne_zero (by norm_num) u
  have a:n/2≠0:=div_ne_zero b.unequal (by norm_num)
  have o:f≠0:=r.ne a
  have l:2*A*f=N+C*c:=by unfold f;field_simp
  have e:2*A*q=H (N+C*c)+C*η-3*(N+C*c):=by unfold q shift;field_simp
  obtain ⟨K,L,y,z,g,h⟩:=rows b l e
  refine ⟨-H f/f,-q/f,-((C*(1-c^2)+(N+C*c)*c)/2)/f,-H q/f,K,L,f,q,
    ⟨u,o,l,e,mul_div_cancel₀ _ o,mul_div_cancel₀ _ o,?_,mul_div_cancel₀ _ o,g,h⟩,
    ⟨r,t,?_,?_,?_,?_,y,z⟩⟩
  · rw [mul_div_cancel₀ _ o];ring
  · simpa only [neg_zero,zero_div] using (neg r.diff).div r a
  · convert (neg t).div r a using 1
    rw [eq_div_iff a]
    ring
  · simpa only [neg_div,div_self a] using (neg w).div r a
  · simpa only [neg_zero,zero_div] using (neg t.diff).div r a

end
end Three.SpaceMatch
