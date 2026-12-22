import ShapeChartFinal

/-! A first-order calculation with algebraic coefficient readings, without a formal series expansion. -/
namespace Three.ShapeMatch
noncomputable section
open Three RatioLocal SpaceRows SpaceForm ShapeRoot
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


structure Step (g : Clock H s) (η : E) : Prop where
  rate : At g η 0
  nz : η≠0
  motion : H η=2*η

def Lead (g : Clock H s) (η a b c : E) :=
  H b=0 ∧ ∃ y,At g y c ∧ a=b+η*y

omit [CharZero E] in
lemma Lead.const (g₀ : Clock H s) (η : E) (h : H a=0) : Lead g₀ η a a 0 :=
  ⟨h,0,At.const g₀ g₀.law.zero,by ring⟩

omit [CharZero E] in
lemma Lead.read (h : Lead g₀ η a b c) (m : Step g₀ η) : At g₀ a b := by
  obtain ⟨u,y,v,rfl⟩:=h
  simpa only [zero_mul,add_zero] using (At.const g₀ u).add (m.rate.mul v)

omit [CharZero E] in
lemma Lead.add (h : Lead g₀ η a b c) (k : Lead g₀ η d e f) :
    Lead g₀ η (a+d) (b+e) (c+f) := by
  obtain ⟨u,y,v,rfl⟩:=h
  obtain ⟨i,z,p,rfl⟩:=k
  exact ⟨by rw [g₀.law.add,u,i,zero_add],_,v.add p,by ring⟩

omit [CharZero E] in
lemma Lead.sub (h : Lead g₀ η a b c) (k : Lead g₀ η d e f) :
    Lead g₀ η (a-d) (b-e) (c-f) := by
  obtain ⟨u,y,v,rfl⟩:=h
  obtain ⟨i,z,p,rfl⟩:=k
  exact ⟨by rw [g₀.law.sub,u,i,sub_self],_,v.sub p,by ring⟩

omit [CharZero E] in
lemma Lead.mul (h : Lead g₀ η a b c) (k : Lead g₀ η d e f) (m : Step g₀ η) :
    Lead g₀ η (a*d) (b*e) (c*e+b*f) := by
  have p:=k.read m
  obtain ⟨u,y,v,rfl⟩:=h
  obtain ⟨i,z,w,rfl⟩:=k
  exact ⟨by rw [prodD g₀.law,u,i,zero_mul,mul_zero,zero_add],_,
    (v.mul p).add ((At.const g₀ u).mul w),by ring⟩

end
end Three.ShapeMatch
