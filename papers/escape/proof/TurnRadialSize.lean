import TurnMetricFinal

/-! The variation theorem with no hypothesis about the energy factor. -/
namespace Three.TurnRadial
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape 
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}


theorem vary (p : 0<e) (g : c e*(γ-1)=8) (t : TurnAway.Axis T S)
    (f : ∀ a,D (c a)=0) (fg : D γ=0) (ft : D T=0) (fs : D S=0) (fh : D h=0)
    (s : TurnShape.System D R w b (c e) γ T S h) :
    ∃ W, Law W ∧ (∀ a,D a=0 → W a=0) ∧ W R=0 ∧ W w=1 := by
  obtain ⟨z,y,_⟩:=TurnGalois.bounds c p g
  have n:=TurnMetric.nonzero ((map_ne_zero c).mpr p.ne') y z (f e) fg ft fs fh s
  exact TurnSize.free p g t f fg ft fs fh s n

omit [CharZero E] in
theorem angular (n : α≠0) (g : γ≠0) (t : TurnAway.Axis P Q) :
    TurnAway.Axis (P/α) (γ^2*Q/α) := by
  rcases t with ⟨m,rfl⟩|⟨rfl,m⟩
  · exact .inl ⟨div_ne_zero m n,by rw [mul_zero,zero_div]⟩
  · exact .inr ⟨zero_div _,div_ne_zero (mul_ne_zero (pow_ne_zero _ g) m) n⟩

end
end Three.TurnRadial
