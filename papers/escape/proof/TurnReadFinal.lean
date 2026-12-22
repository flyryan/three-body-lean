import TurnReadDegree

/-! All factors off the energy locus give the same reading at every eligible angular place. -/
namespace Three.TurnRead
noncomputable section
open TurnField LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {p : (FieldOf K)[X]} {b : FieldOf K} {x y A : E} {a r : K}


variable [CharZero K] [CharZero E] (t : Board φ ψ D Z δ d) (f : Face φ A P)
include t f

omit [CharZero K] [CharZero E] in
theorem scalar_value (u : K) : Value P (ψ (C (scalar K u))) (scalar K u) := by
  have g:=P.const (scalar K u)
  rw [f.1,RingHom.comp_apply] at g
  rwa [t.scalar_eq]

theorem coefficient (z : Z A=0) (i : ℕ) (h : D (ψ (C b)*A^i)=0) :
    ∃ u,Value P (ψ (C b)) (scalar K u) := by
  obtain ⟨a,n,s⟩:=f.2
  obtain ⟨r,hr⟩:=t.other.restrict z
  rw [hr,←map_pow,←map_mul,←map_pow,←map_mul,t.other.varies] at h
  have l:=t.other.inj (h.trans (map_zero _).symm)
  obtain ⟨c,q⟩:=t.fixed _ (C_injective (l.trans (map_zero _).symm))
  have bn:=s.ne ((map_ne_zero_iff _ (scalar K).injective).mpr n)
  have e:=scalar_value t f c
  rw [←q,map_mul,map_pow,map_mul,map_pow,←hr] at e
  have j:=e.div (s.pow i) (pow_ne_zero _ ((map_ne_zero_iff _ (scalar K).injective).mpr n))
  refine ⟨c/a^i,?_⟩
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ bn),q,←map_pow,←map_div₀] at j

theorem common (z : Z A=0) (m : p.Monic) (k : TurnMonic.Normal ψ D Z A p) :
    Reads P (ratio Z (ψ p)) (p.natDegree:K) := by
  have g:=P.const (coordinate K)
  rw [f.1,RingHom.comp_apply] at g
  apply degree (show Value P (ψ X) (coordinate K) by rw [t.first]; exact g) m _ (t.other.by_degree p)
  intro i n
  obtain ⟨j,h⟩:=k.coeff i n
  exact coefficient t f z j h

end
end Three.TurnRead
