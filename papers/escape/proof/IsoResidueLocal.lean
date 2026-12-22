import IsoResidueDerivative

/-! At a simple pole over a critical point of A the weighted slope is forced. -/
namespace Three.IsoResidue
noncomputable section
open LinePole LogPole
variable {E : Type*} [Field E] [CharZero E] {D Z : E → E} {S : Subring E}
  {A F h L X u P Q J R B : E} {N : ℕ} {c : ℕ → E}


structure Branch (S : Subring E) (u A F : E) (D Z : E → E) : Prop extends Local S u where
  step : D u = 1
  stableD : Stable S D
  stableZ : Stable S Z
  ori : A∈S
  neA : A≠0
  invA : A⁻¹∈S
  pole : Simple S u F
  critical : D A * F∈S

lemma recover (p : Local S u) (d : Law D) (s : Stable S D) (w : D u=1)
    (e : u*D X∈S) : X∈S := by
  apply Locus.transverse d s p.reg p.ints (by rw [w];exact one_ne_zero)
    (by rw [w,inv_one];exact S.one_mem) (p.clear X) S.zero_mem
  rwa [zero_mul,sub_zero]

lemma Branch.vanish (p : Branch S u A F D Z)
    (d : Law D) (g : h∈S) (l : D L∈S)
    (q : D R = 2*(A*F*(3*D L+(N:E)*(D A*F)) - (D A*h+D A*F)*Z L - h*D A*L)) :
    (3*D L+(N:E)*(D A*F))/u∈S := by
  let m := 3*D L+(N:E)*(D A*F)
  have y : L∈S := recover p.toLocal d p.stableD p.step (S.mul_mem p.reg l)
  have i : D A∈S := p.stableD _ p.ori
  have r3 : (3:E)∈S := by simp
  have r2 : (2:E)∈S := by simp
  have k : m∈S := S.add_mem (S.mul_mem r3 l) (S.mul_mem (by simp) p.critical)
  have b : (D A*h+D A*F)*Z L∈S :=
    S.mul_mem (S.add_mem (S.mul_mem i g) p.critical) (p.stableZ _ y)
  have c : h*D A*L∈S := S.mul_mem (S.mul_mem g i) y
  have w : u*D R∈S := by
    rw [q,mul_left_comm u 2,mul_sub u,mul_sub u,←mul_assoc u (A*F),mul_left_comm u A F]
    exact S.mul_mem r2 (S.sub_mem (S.sub_mem (S.mul_mem (S.mul_mem p.ori p.pole.value) k)
      (S.mul_mem p.reg b)) (S.mul_mem p.reg c))
  have v := p.stableD R (recover p.toLocal d p.stableD p.step w)
  have t : (2:E)⁻¹∈S := by simpa only [Nat.cast_one,one_add_one_eq_two] using p.ints 1
  have e : A*F*m∈S := by
    rw [show A*F*m=(2:E)⁻¹*D R+h*D A*L+(D A*h+D A*F)*Z L by
      rw [q,←mul_assoc,inv_mul_cancel₀ (by norm_num : (2:E)≠0)]
      unfold m;ring]
    exact S.add_mem (S.add_mem (S.mul_mem t v) c) b
  change m/u∈S
  rw [show m/u=(A*F*m)*A⁻¹*(u*F)⁻¹ by
    have := p.neA
    have := p.ne
    have := p.pole.ne
    field_simp]
  exact S.mul_mem (S.mul_mem e p.invA) p.pole.inv

end
end Three.IsoResidue
