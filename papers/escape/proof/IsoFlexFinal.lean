import IsoFlexClosed

/-! An infinitesimal velocity variation for every changing reduced shape at any energy. -/
namespace Three.IsoFlex
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ} {F W : E → E}
  {x y u v R α γ I k j : E}


omit [CharZero E] in
theorem descend {L : Type*} [Field L] {T : L → L}
    (i : E →+* L) (d : ∀ z,T (i z)=i (F z))
    (a : LineFlex.Flex T (i x) (i y) (i u) (i v)) :
    LineFlex.Flex F x y u v := by
  obtain ⟨Y,l,f,h,k,t⟩ := a
  have g (z : E) (b : F z=0) : Y (i z)=0 := f _ (by rw [d,b,map_zero])
  rcases t with s | s
  · obtain ⟨V,r,o,j⟩:=LineZero.restrict i l s
    exact ⟨V,r,fun z b=>o z (g z b),o x h,o y k,Or.inl (j.trans_ne one_ne_zero)⟩
  obtain ⟨V,r,o,j⟩:=LineZero.restrict i l s
  exact ⟨V,r,fun z b=>o z (g z b),o x h,o y k,Or.inr (j.trans_ne one_ne_zero)⟩

theorem changing (m : Motion c e F x y u v R α γ)
    (w : area x y u v≠0) : LineFlex.Flex F x y u v := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨T,l,t⟩:=extend_rule i.injective (m.law.post i)
  have g : ∀ z,T (i z)=i (F z):=t
  apply descend i g
  apply closed (IsoNull.extension m i l g)
  have u₀ := (map_ne_zero_iff _ i.injective).mpr w
  simpa only [area,map_sub,map_mul] using u₀

end
end Three.IsoFlex
