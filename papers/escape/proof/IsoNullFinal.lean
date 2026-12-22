import IsoNullAcceleration

/-! Radial freedom is automatic over every field carrying the reduced force law. -/
namespace Three.IsoNull
noncomputable section
open ZPlane LogPole LinePole IsoRatio Polynomial
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E} [CharZero E]


theorem radial (m : Motion c e F x y u v R α γ) (j : area x y u v≠0) :
    ∃ U, Law U ∧ (∀ t, F t=0 → U t=0) ∧ U x=x ∧ U y=y :=
  IsoPositions.radial m j (velocity m j)

theorem free (m : Motion c e F x y u v R α γ) (j : area x y u v≠0) :
    LineChart.Free (LineFlex.constants m.law).subtype x y :=
  IsoPositions.independent m j (velocity m j) (fun t => t.property)

omit [CharZero E] in
theorem extension {L : Type*} [Field L] {T : L → L}
    (m : Motion c e F x y u v R α γ)
    (g : E →+* L) (l : Law T) (h : ∀ z, T (g z)=g (F z)) :
    Motion (g.comp c) e T (g x) (g y) (g u) (g v) (g R) (g α) (g γ) := by
  refine ⟨l,fun s => ?_,m.pos,?_,?_,?_,(map_ne_zero g).mpr m.na,
    (map_ne_zero g).mpr m.ng,(map_ne_zero g).mpr m.nx,(map_ne_zero g).mpr m.nr,?_,?_,?_,?_,?_⟩
  · rw [RingHom.comp_apply,h,m.fixed,map_zero]
  · simpa only [RingHom.comp_apply,map_mul,map_sub,map_one,map_ofNat] using congrArg g m.units
  · rw [h,m.ax,map_zero]
  · rw [h,m.gm,map_zero]
  · simpa only [map_pow,map_sub,map_one,map_mul,map_div₀] using congrArg g m.shape
  · rw [h,m.left]
  · rw [h,m.right]
  · rw [h]
    simpa only [IsoRatio.radial,RingHom.comp_apply,map_mul,map_pow,map_neg,map_sub,map_one,
      map_div₀] using congrArg g m.first
  rw [h]
  simpa only [RingHom.comp_apply,map_mul,map_pow,map_neg,map_div₀] using congrArg g m.second

end
end Three.IsoNull
