import PhaseViewData

/-! At least one detecting coordinate on a rotating axis has a nonzero normalized partner. -/
namespace Three.PhaseView
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {C ω : E}


variable (m : Axis F X U x u s)
include m

theorem partner (i : Fin 3) (n : z≠0) (h : z^2=spin X U) :
    F z=0 ∧ F (X i/x)= -(z/x^2)*(slip X U x u i/z) ∧
      F (slip X U x u i/z)=z/x^2*(X i/x) := by
  have g : F z=0:=square m.law n (by rw [h,m.constant])
  refine ⟨g,?_,?_⟩
  · rw [m.project]
    field_simp [m.nx]
  rw [quotient m.law n,m.companion,g,←h]
  rw [mul_zero,zero_div,sub_zero]
  field_simp [m.nx]

theorem choose [LinearOrder E] [IsStrictOrderedRing E]
    (roots : Umbilic.Roots E) (g : X ×₃ U≠0) :
    ∃ i z C b, slip X U x u i≠0 ∧ View F X x i z C b := by
  obtain ⟨i,j⟩:=m.choose g
  have p : 0<spin X U:=Umbilic.pos g
  obtain ⟨z,k⟩:=roots _ p
  have n : z≠0:=left_ne_zero_of_mul (k.trans_ne p.ne')
  obtain ⟨w,f,r⟩:=partner m i n (by rw [sq,k])
  have nb:=div_ne_zero j n
  have h : 0<(X i/x)^2+(slip X U x u i/z)^2:=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero nb)
  obtain ⟨C,t⟩:=roots _ h
  have c : C≠0:=left_ne_zero_of_mul (t.trans_ne h.ne')
  obtain ⟨v,a,d,e⟩:=normalize m.law f r (by rw [sq C,t]) c
  exact ⟨i,z,C,_,j,n,c,div_ne_zero nb c,w,v,a,d,e⟩

end
end Three.PhaseView
