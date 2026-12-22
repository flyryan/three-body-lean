import LineGapsOrdered

/-! Descent of the scale variation to any characteristic-zero field of motion. -/
namespace Three.LineGaps
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {E : Type*} [Field E] [CharZero E] {a b c : ℝ} {k : ℝ →+* E}
  {x y u v J : E} {D : E → E}


omit [CharZero E] in
theorem Motion.map {L : Type*} [Field L] {T : L → L} (m : Motion k D x y u v a b c)
    (e : E →+* L) (l : Law T) (f : ∀ z, T (e z)=e (D z)) :
    Motion (e.comp k) T (e x) (e y) (e u) (e v) a b c := by
  refine ⟨l,fun z => ?_,(map_ne_zero e).mpr m.nz,?_,?_,?_,?_⟩
  · rw [RingHom.comp_apply,f,m.fixed,map_zero]
  · rw [f,m.left]
  · rw [f,m.right]
  · rw [f]
    simpa only [LineBalance.first,Δ,RingHom.comp_apply,map_pow,map_mul,map_neg,map_add,
      map_sub,map_div₀,map_one] using congrArg e m.first
  rw [f]
  simpa only [LineBalance.second,RingHom.comp_apply,map_pow,map_mul,map_add,
    map_sub,map_div₀,map_one] using congrArg e m.second

theorem from_field (m : Motion k D x y u v a b c) (g : x*v-y*u≠0)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    ∃ U, Law U ∧ (∀ z, D z=0 → U z=0) ∧ U x=x ∧ U y=y := by
  let e := algebraMap E (AlgebraicClosure E)
  obtain ⟨T,l,h⟩ := extend_rule e.injective (m.law.post e)
  have q : e x*e v-e y*e u≠0 := by simpa only [map_mul,map_sub] using (map_ne_zero e).mpr g
  obtain ⟨W,r,t,p,w⟩ := radial (m.map e l h) q ha hb hc
  obtain ⟨V,b,z,j⟩ := LineZero.restrict e r (p.trans_ne ((map_ne_zero e).mpr m.nz))
  refine ⟨_,b.scale x,fun a i => ?_,by rw [j,mul_one],?_⟩
  · rw [z a (t _ (by rw [h,Function.comp_apply,i,map_zero])),mul_zero]
  have y' : V (y/x)=0 := by
    apply z
    rw [map_div₀,div_eq_mul_inv,prodD r,LineResidue.inv r ((map_ne_zero e).mpr m.nz),p,w]
    field_simp [(map_ne_zero e).mpr m.nz]
    ring
  have v' := prodD b (y/x) x
  rw [div_mul_cancel₀ _ m.nz,y',zero_mul,zero_add,j,mul_one] at v'
  rw [v',mul_div_cancel₀ _ m.nz]

end
end Three.LineGaps
