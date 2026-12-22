import IsoPairFree

/-! Unequal growth rates force algebraic freedom. Equal ones force equal lengths. -/
namespace Three.IsoPair
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {G m M : ℝ}
  {F W : E → E} {x d a b y : E}


variable (s : Model c G m M F x d a b)
include s

omit [CharZero E] in
lemma extension {L : Type*} [Field L] {T : L → L}
    (i : E →+* L) (l : Law T) (h : ∀ q,T (i q)=i (F q)) :
    Model (i.comp c) G m M T (i x) (i d) (i a) (i b) := by
  have e : width (i x) (i d)=i (width x d) := by simp only [width,map_pow,map_sub,map_mul,map_ofNat]
  refine ⟨l,fun t => by rw [RingHom.comp_apply,h,s.fixed,map_zero],s.gravity,
    s.twin,s.apex,(map_ne_zero i).mpr s.nx,(map_ne_zero i).mpr s.nd,
    e.trans_ne ((map_ne_zero i).mpr s.nw),?_,?_,?_,?_⟩
  · rw [h,s.base,map_mul]
  · rw [e,h,s.height,map_mul,map_mul,map_ofNat]
  · simp only [h,s.left,along,map_sub,map_pow,map_neg,map_add,map_div₀,map_mul,map_ofNat,
      RingHom.comp_apply]
  simp only [h,s.right,across,map_sub,map_pow,map_neg,map_add,map_div₀,map_mul,map_ofNat,
    RingHom.comp_apply]

theorem changing (n : a≠b) : LineFlex.Flex F x d a b := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨T,l,t⟩:=extend_rule i.injective (s.law.post i)
  have g : ∀ z,T (i z)=i (F z):=t
  exact IsoFlex.descend i g (closed (extension s i l g) (i.injective.ne n))

theorem same (h : a=b) : x^3=d^3 := by
  have k := s.left
  rw [h,s.right,sub_left_inj] at k
  have m₀ := (map_ne_zero_iff _ c.injective).mpr s.twin.ne'
  have g₀ := (map_ne_zero_iff _ c.injective).mpr s.gravity.ne'
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:E)≠0) m₀) g₀)
  rw [along,across] at k
  field_simp [s.nx,s.nd] at k
  linear_combination -c G*k

end
end Three.IsoPair
