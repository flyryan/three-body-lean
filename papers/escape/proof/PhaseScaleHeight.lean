import PhaseScaleData

/-! Rescale the doubled altitude by a constant and choose its length in the real field. -/
namespace Three.PhaseScale
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis IsoPair
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {G m M : ℝ} [LinearOrder E] [IsStrictOrderedRing E]


variable (p : Pair c G m M F X Y U V₀ x d)
include p

omit [CharZero E] [IsStrictOrderedRing E] in
theorem Pair.altitude (h : F k=0) (n : y≠0) (l : k^2*(Y ⋆₃ Y)=y^2) :
    Axis F (k • Y) (k • V₀) y (F y) (across c G m M d) := by
  refine ⟨p.law,n,?_,?_,?_,rfl⟩
  · rw [mul_dot,dot_mul,←mul_assoc,←sq,l]
  · rw [dif_smul p.law,h,zero_smul,zero_add,p.second]
  · rw [dif_smul p.law,h,zero_smul,zero_add,p.other,smul_comm]

theorem Pair.normalize (roots : Umbilic.Roots E) :
    ∃ k y,k≠0 ∧ F k=0 ∧ (2*d)^2=x^2+c (shape m M)*y^2 ∧
      Axis F (k • Y) (k • V₀) y (F y) (across c G m M d) := by
  obtain ⟨k,a⟩:=roots _ (inv_pos.mpr p.shape_pos)
  rw [←sq] at a
  have n : k≠0:=fun h=>by
    rw [h,zero_pow (by decide : 2≠0)] at a
    exact (inv_pos.mpr p.shape_pos).ne a
  have f : F k=0:=PhaseView.square p.law n (by rw [a,←map_inv₀,p.fixed])
  have q:=mul_pos (sq_pos_of_ne_zero n) (Umbilic.pos p.height_ne)
  obtain ⟨y,b⟩:=roots _ q
  rw [←sq] at b
  have t : y≠0:=fun h=>by
    rw [h,zero_pow (by decide : 2≠0)] at b
    exact q.ne b
  refine ⟨k,y,n,f,?_,p.altitude f t b.symm⟩
  rw [b,a,←mul_assoc,mul_inv_cancel₀ p.shape_pos.ne',one_mul,p.span,width]
  ring

end
end Three.PhaseScale
