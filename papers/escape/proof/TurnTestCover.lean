import TurnTestProduct

/-! Both factorizations of the energy numerator pass the three-place test. -/
namespace Three.TurnTest
noncomputable section
open TurnField TurnRead TurnThree TurnEnergy IsoGlobal TurnSplit TurnProject LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h g b r s : FieldOf K} {q A H U L x : E} {k β : FieldOf K} {N : ℕ} {c : ℕ → E} {F : Point (FieldOf K) E → Prop}


theorem energy (t : Board φ ψ D Z δ d) (z : Z A=0) (n : q≠0)
    (m : TurnSplit.Positions φ F (q*ψ X) (q*ψ (C g)))
    (e : ψ (C h)=φ (C k)) (v : q^2*ψ (C b)=φ (C β)) (l : β≠0) :
    ∃ P Q R, F P ∧ F Q ∧ F R ∧ EnergyTest φ ψ D Z A P Q R (curve h g b) := by
  obtain ⟨P,i,f,v₀,r⟩:=m.low
  obtain ⟨Q,j,u,⟨c₀,c₁⟩,s⟩:=m.high
  have gn : g≠0:=fun y=>s (by rw [y,map_zero,map_zero,mul_zero];exact Q.S.zero_mem)
  rcases TurnEnergy.cover h g b gn with a|⟨a,x,y,o,p,r'⟩
  · refine ⟨P,Q,Q,i,j,j,TurnWhole.irreducible_test t z n a ?_ r ?_ ?_ v₀ ?_ s ?_ c₀ c₁⟩
    · rw [e];exact TurnSplit.regular f _
    · rw [v];exact (map_ne_zero_iff _ t.original.inj).mpr (C_ne_zero.mpr l)
    · rw [v,show φ (C β)=(φ.comp C) β from rfl,←map_inv₀];exact TurnSplit.regular f _
    · rw [e];exact TurnSplit.regular u _
    rw [v];exact TurnSplit.regular u _
  have w:=positive t e a
  have h₁:=prod t e a v p
  have h₂:=sum (q:=q) t e a o
  have b₁:=div_ne_zero l w
  exact TurnSplit.split t z n m a r' _ _ (neg_ne_zero.mpr (inv_ne_zero w))
    (by rw [h₁];exact (map_ne_zero_iff _ t.original.inj).mpr (C_ne_zero.mpr b₁)) h₁ h₂

end
end Three.TurnTest
