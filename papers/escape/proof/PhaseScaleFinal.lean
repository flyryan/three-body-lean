import PhaseScaleSpin

/-! A variation for the rescaled altitude works in the original coordinates. -/
namespace Three.PhaseScale
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis IsoPair
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {G m M : ℝ} [LinearOrder E] [IsStrictOrderedRing E]


omit [CharZero E] [LinearOrder E] [IsStrictOrderedRing E] in
theorem unscale (n : k≠0) (f : F k=0)
    (h : PhaseCancel.Moves F X (k • Y) U (k • V₀)) :
    PhaseCancel.Moves F X Y U V₀ := by
  obtain ⟨L,l,u,a,b,w⟩:=h
  rw [dif_smul l,u k f,zero_smul,zero_add] at b w
  exact ⟨L,l,u,a,(smul_eq_zero.mp b).resolve_left n,
    w.imp_right (fun t h=>t (by rw [h,smul_zero]))⟩

end
end Three.PhaseScale
