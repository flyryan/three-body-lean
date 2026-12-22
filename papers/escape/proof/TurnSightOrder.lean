import TurnAxisFinal

/-! A multiplier vanishing at a simple pole removes it even in an equivalent uniformizer. -/
namespace Three.TurnSight
noncomputable section
open TurnField TurnRead TurnProject TurnAxis IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x y L w' : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


omit [CharZero E] in
theorem clears (v : IsoCover.good S D Z A F) (p : x∈S) (q : x⁻¹∉S) :
    x*F∈S := by
  rcases v with k|⟨u,l,m⟩
  · exact S.mul_mem p k
  obtain ⟨r,h,e⟩:=(l.toLocal.decide p).resolve_left q
  rw [e,mul_comm u,mul_assoc]
  exact S.mul_mem h m.value

omit [CharZero E] in
theorem small_pole {a b : E} (l : Local S y) (v : IsoCover.good S D Z A F)
    (p : Multiple S y x) (n : x≠0) (k : a∈S) (e : x^2*W=b)
    (m : b⁻¹∈S) (bn : b≠0) : a+F+W∉S := by
  have r:x∈S:=by
    obtain ⟨j,u,g⟩:=p
    exact g.symm ▸ S.mul_mem l.reg u
  have j:=clears v r (fun i=>l.impossible p i n)
  intro h
  have f : x*W∈S:=by
    convert S.sub_mem (S.mul_mem r (S.sub_mem h k)) j using 1
    ring
  apply l.impossible _ m bn
  rw [←e,pow_two,mul_assoc]
  exact p.times f

end
end Three.TurnSight
