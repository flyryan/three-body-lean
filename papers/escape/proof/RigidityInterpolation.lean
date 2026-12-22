import RigidityAlternative

/-! Two distinct scalar values suffice for an affine formula for their derivatives. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere
variable {i k : Edge}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma interpolate (D : E → E) (a b : E) :
    ∃ s t : E, D a=s+t*a ∧ D b=s+t*b := by
  by_cases z : a=b
  · exact ⟨D a,0,by ring,by rw [←z];ring⟩
  let t := (D a-D b)/(a-b)
  have u : t*(a-b)=D a-D b := div_mul_cancel₀ _ (sub_ne_zero.mpr z)
  exact ⟨D a-t*a,t,by ring,by linear_combination u⟩

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma two_values (D : E → E) {i j : Edge} (n : i≠j) (z : f i=f j) :
    ∃ p s : E, ∀ k, D (f k)=p+s*f k := by
  have q : ∃ u v : E, ∀ k, f k=u ∨ f k=v := by
    have t : f .x=f .y ∨ f .x=f .z ∨ f .y=f .z := by
      cases i <;> cases j <;>
        first
        | exact (n rfl).elim
        | exact Or.inl z
        | exact Or.inl z.symm
        | exact Or.inr (Or.inl z)
        | exact Or.inr (Or.inl z.symm)
        | exact Or.inr (Or.inr z)
        | exact Or.inr (Or.inr z.symm)
    rcases t with e|e|e
    · exact ⟨f .x,f .z,fun k => by cases k <;> simp [←e]⟩
    · exact ⟨f .x,f .y,fun k => by cases k <;> simp [←e]⟩
    exact ⟨f .x,f .y,fun k => by cases k <;> simp [←e]⟩
  obtain ⟨u,v,l⟩ := q
  obtain ⟨p,s,x,y⟩ := interpolate D u v
  refine ⟨p,s,fun k => ?_⟩
  rcases l k with e|e
  · rw [e,x]
  rw [e,y]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma converse (h : Delta g D) (p : D ∘ Q=pull m g f Q)
    {i j : Edge} (n : i≠j) (z : f i=f j) :
    ∃ a b : E, D ∘ pull m g f Q=a • Q+b • pull m g f Q := by
  obtain ⟨v,t,l⟩ := two_values D n z
  obtain ⟨c,d,s⟩ := repeated m g f Q
  have e : D ∘ f=(1:E) • (fun _ : Edge => v)+t • f := by
    rw [one_smul]
    exact funext l
  refine ⟨-(g m.mass)*v-d,t+c,?_⟩
  rw [change_pull m h,p,s,e,pull_pair,one_smul,common]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

end
end Three.Rigidity
