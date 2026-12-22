import TurnEnergyFinal

/-! At a pole of one of two factors whose product is a unit, the other vanishes. -/
namespace Three.TurnRoot
noncomputable section
open TurnField TurnProject IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E} {S : Subring E}
  {φ : K[X] →+* E} {a b : K} {x y u G w z : E}


theorem inverse_small (l : Local S u) (k : x∉S) : Multiple S u x⁻¹ := by
  obtain ⟨m,v⟩:=TurnProject.order l k
  cases m with
  | zero => exact (Nat.lt_irrefl _ v.pos).elim
  | succ n =>
    refine ⟨u^n*(u^(n+1)*x)⁻¹,S.mul_mem (S.pow_mem l.reg _) v.inv,?_⟩
    rw [←mul_assoc,←pow_succ',mul_inv_rev,mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ l.ne),
      mul_one]

theorem partner (l : Local S u) (p : x*y∈S) (k : x∉S) : Multiple S u y := by
  have n : x ≠ 0 := fun a=>k (a.symm ▸ S.zero_mem)
  have s:=(inverse_small l k).times p
  rwa [inv_mul_cancel_left₀ n] at s

theorem transfers (l : Local S u) (p : x*y∈S) (k : x∉S) : x+y∉S := by
  intro h
  obtain ⟨b,v,q⟩:=partner l p k
  have r:y∈S:=q.symm ▸ S.mul_mem l.reg v
  exact k (by simpa only [add_sub_cancel_right] using S.sub_mem h r)

end
end Three.TurnRoot
