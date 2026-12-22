import TurnSizeTranscendental

/-! Vary inverse size with shape and the entire constant field fixed. -/
namespace Three.TurnSize
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {β : E}


theorem vary [IsAlgClosed K] [IsAlgClosed E] (k : ℝ →+* K) (l : 0<α)
    (g : k α*(γ-1)=8) (t : TurnAway.Axis T S) (f : ∀ c,D (i c)=0)
    (s : TurnShape.System D R w β (i (k α)) (i γ) (i T) (i S) (i h))
    (n : metric (i γ) R (sizeRate D R w)≠0) :
    ∃ W, Law W ∧ (∀ a,W (i a)=0) ∧ W R=0 ∧ W w=1 := by
  obtain ⟨j,m⟩:=LinePlaces.variable_map s.law s.step f
  obtain ⟨W,q,y,v⟩:=LineKinetic.vary (transcendental k l g t m f s n)
  exact ⟨W,q,fun c => y ⟨_,⟨_,m.base c⟩⟩,y ⟨_,⟨_,m.var⟩⟩,v⟩

omit [CharZero K] [CharZero E] in
theorem axis_map (i : K →+* E) : TurnAway.Axis (i T) (i S) ↔ TurnAway.Axis T S := by
  simp only [TurnAway.Axis,map_eq_zero_iff i i.injective,ne_eq]

theorem closed_field [IsAlgClosed E] {c : ℝ →+* E} {γ T S h : E} (l : 0<α)
    (g : c α*(γ-1)=8) (t : TurnAway.Axis T S) (f : ∀ a,D (c a)=0)
    (fg : D γ=0) (ft : D T=0) (fs : D S=0) (fh : D h=0)
    (s : TurnShape.System D R w β (c α) γ T S h)
    (n : metric γ R (sizeRate D R w)≠0) :
    ∃ W, Law W ∧ (∀ a,D a=0 → W a=0) ∧ W R=0 ∧ W w=1 := by
  let U:=LineFlex.constants s.law
  have : IsAlgClosed U:=LineGaps.closed s.law
  let k : ℝ →+* U:=c.codRestrict U f
  have a : k α*((⟨γ,fg⟩:U)-1)=8:=by
    apply U.subtype.injective
    rw [map_mul,map_sub,map_one,map_ofNat]
    exact g
  have b : TurnAway.Axis (⟨T,ft⟩:U) (⟨S,fs⟩:U) := (axis_map U.subtype).mp t
  obtain ⟨W,u,w₀,r,y⟩:=vary (i:=U.subtype) (h:=⟨h,fh⟩) (β:=β) k l a b
    (D:=D) (R:=R) (w:=w) (fun c=>c.property) s n
  exact ⟨W,u,fun x h₀=>w₀ ⟨x,h₀⟩,r,y⟩

end
end Three.TurnSize
