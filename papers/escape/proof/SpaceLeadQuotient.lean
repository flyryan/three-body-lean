import SpaceLeadTerms

/-! Reading a divided difference and its logarithmic derivative at the missing side. -/
namespace Three.SpaceLead
noncomputable section
open Three RatioLocal SpaceRows SpaceForm 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


omit [CharZero E] in
lemma Lead.congr (h : Lead g₀ η a b c) (k : a=d) (l : b=e) (v : c=f) :
    Lead g₀ η d e f := by rwa [←k,←l,←v]

omit [CharZero E] in
lemma Lead.square (h : Lead g₀ η a b c) (m : Step g₀ η) :
    Lead g₀ η (a^2) (b^2) (2*b*c) := by
  exact (h.mul h m).congr (by ring) (by ring) (by ring)

omit [CharZero E] in
lemma Lead.cut (h : Lead g₀ η a 0 c) (m : Step g₀ η) : at0 g₀ (a/η) c := by
  obtain ⟨_,y,t,rfl⟩:=h
  rw [zero_add,mul_div_cancel_left₀ _ m.nz]
  exact t

omit [CharZero E] in
lemma Lead.rate (h : Lead g₀ η a b c) (m : Step g₀ η) : at0 g₀ (H a/η) (2*c) := by
  obtain ⟨f,y,t,rfl⟩:=h
  have i:at0 g₀ 2 2:=by simpa using at0.nat g₀ 2
  convert (i.mul t).add t.diff using 1
  · rw [g₀.law.add,prodD g₀.law,f,m.motion,div_eq_iff m.nz]
    ring
  · ring

/-- n = (λ−λ⁻¹)/2, c₀=(λ+λ⁻¹)/2. -/
structure Start (g : Clock H s) (η c A C M N n c₀ A₀ C₀ : E) : Prop extends Step g η where
  angle : Lead g η c c₀ (1/2)
  plus : Lead g η A A₀ 0
  minus : Lead g η C C₀ 0
  trace : at0 g M (-1)
  delta : Lead g η (N+C*c) (n*A₀) (C₀/2)
  balance : c₀*A₀-n*C₀=1
  gap : 1-c₀^2= -n^2
  sum : A₀≠0
  unequal : n≠0

end
end Three.SpaceLead
