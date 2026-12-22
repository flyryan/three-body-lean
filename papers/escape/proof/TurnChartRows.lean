import TurnChartScale

/-! Recover all polynomial coefficients from their degrees under size scaling. -/
namespace Three.TurnChart
noncomputable section
open TurnField TurnRead TurnTest TurnProject IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {h b σ : FieldOf K} {A H U q W F x : E} {N : ℕ} {c : ℕ → E}


variable (t : Board φ ψ D Z δ d)
include t

theorem first (n : δ h=0) : ∃ h',φ (C h)=ψ (C h') :=
  t.other.restrict (by rw [(t.original.value _).2,n,map_zero,map_zero])

theorem second (n : Z F= -F) : ∃ g,radius φ*F=ψ (C g) :=
  t.other.restrict (by rw [prodD t.original.dy,radial t.original t.data,n,mul_neg,add_neg_cancel])

theorem last (n : Z W= -2*W) : ∃ b',(radius φ)^2*W=ψ (C b') := by
  apply t.other.restrict
  rw [pow_two,prodD t.original.dy,prodD t.original.dy,radial t.original t.data,n]
  ring

theorem chart (a : Z A=0) (an : A≠0) (qn : q≠0) (hn : δ h=0)
    (bn : b≠0) (k : q^2*W=φ (C b)) (l : Z F= -F) (v : Z W= -2*W)
    (g : TurnSplit.Positions φ (reads_zero φ Z A x) (q*radius φ) (q*(radius φ*F))) :
    ∃ u r s,Diagram φ ψ Z A (φ (C h)+F+W) q x u r s h ((coordinate K)^2*b) := by
  obtain ⟨u,j⟩:=first t hn
  obtain ⟨r,i⟩:=second t l
  obtain ⟨s,m⟩:=last t v
  have p:coordinate K≠0:=(map_ne_zero_iff _ (parameter K).inj).mpr X_ne_zero
  refine ⟨u,r,s,a,an,qn,mul_ne_zero (pow_ne_zero _ p) bn,?_,j.symm,?_,?_⟩
  · rw [TurnEnergy.curve,map_add,map_add,map_mul,map_mul,map_pow,t.first,←m,←i,←j]
    ring
  · rw [←m,map_mul,map_mul,←k,map_pow,map_pow,radius]
    ring
  rwa [t.first,←i]

end
end Three.TurnChart
