import TurnProjectPole

/-! The projected exact derivative agrees at the two opposite unit points. -/
namespace Three.TurnProject
noncomputable section
open TurnCritical IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E}
  {δ : K → K} {D Z : E → E} {A H F U L g u x y : E} {S : Subring E}
  {N : ℕ} {c : ℕ → E} {a b : K} {p : Point K E}


def Support (φ : K[X] →+* E) (A F H : E) :=
  ∀ p : K[X], ∀ j : Prime p, A∈atPrime φ j →
    ∀ u : E,Local (atPrime φ j) u → Simple (atPrime φ j) u F → H∉atPrime φ j

variable (t : LineField.Chart φ D Z δ)
include t

theorem cleared (o : Conditions φ D Z A F) (s : Support φ A F H)
    (r : Recurrence D (IsoResidue.along D Z A) H N c)
    (e : D L=F*TurnCritical.last D Z A N c) :
    φ X^2*(F*TurnCritical.last D Z A N c)∈φ.range := by
  apply Locus.polynomial t.inj (fraction_mem t.toParameter _)
  intro p j
  by_cases k : p ∣ X
  · exact IsoGlobal.transfer t.inj prime_X j k (origin t o.here o.start (c N))
  obtain ⟨a,y⟩ := o.away p j k
  let S:=atPrime φ j
  apply S.mul_mem (S.pow_mem (image φ j X) 2)
  rcases y with w|⟨u,v,f⟩
  · apply t.no_simple j e
    rw [TurnCritical.last,mul_left_comm]
    exact S.mul_mem w ((local_at t.toParameter j).log
      (IsoResidue.law t.dx t.dy) (IsoResidue.stable (t.stableD j) (t.stableZ j) a) _)
  obtain ⟨m,b⟩:=order v.toLocal (s p j a u v.toLocal f)
  have l:TurnCritical.last D Z A N c∈S:=by
    rw [TurnCritical.last,ratio,div_eq_mul_inv]
    exact S.mul_mem (v.sy _ (TurnPole.regular v b r N le_rfl))
      (TurnPole.units v b r N le_rfl).2
  rw [←e]
  apply v.sx L
  apply IsoResidue.recover v.toLocal t.dx v.sx v.du
  rw [e,←mul_assoc]
  exact S.mul_mem f.value l

theorem equal (o : Conditions φ D Z A F) (s : Support φ A F H)
    (r : Recurrence D (IsoResidue.along D Z A) H N c)
    (e : D L=F*TurnCritical.last D Z A N c) :
    ∃ a : K,Value (place t 1) (F*TurnCritical.last D Z A N c) a ∧
      Value (place t (-1)) (F*TurnCritical.last D Z A N c) a := by
  obtain ⟨j,l,v⟩:=exact_form t (cleared t o s r e)
    (infinity t r.last o.far o.speed o.slope) e
  rw [v]
  exact ⟨_,at_unit t j l (by norm_num),at_unit t j l (by norm_num)⟩

end
end Three.TurnProject
