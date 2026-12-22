import TurnPrimeLocal

/-! Every prime of a reduced factor belongs to one of three classes. -/
namespace Three.TurnPrime
noncomputable section
open TurnField LineField ZPlane LogPole LinePole Locus Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero E] {ψ : K[X] →+* E}
  {D Z Y : E → E} {d : K → K} {S : Subring E} {p w : K[X]}
  {u x y H A L : E}


def Admissible (ψ : K[X] →+* E) (D Y : E → E) (w : K[X]) {p : K[X]} (j : Prime p) :=
  p ∣ w ∨ Multiple (atPrime ψ j) (ψ p) (D (ψ p)) ∨ Multiple (atPrime ψ j) (ψ p) (Y (ψ p))

variable (m : Swap ψ D Z d) (j : Prime p) 
include m j

omit [CharZero E] in
lemma stableD : Stable (atPrime ψ j) D :=
  Locus.stable m.inj j m.angle (fun q=>by rw [m.by_coefficient];exact image _ _ _)

omit [CharZero E] in
lemma stableZ : Stable (atPrime ψ j) Z :=
  Locus.stable m.inj j m.scale (fun q=>by rw [m.by_degree];exact image _ _ _)

theorem factor [CharZero K] (h : p.Monic) (a : A∈ψ.range) (n : H≠0) (e : H*(ψ X)^2=ψ w)
    (k : x≠0) (v : D L=H*ratio (IsoResidue.along D Z A) x)
    (b : Multiple (atPrime ψ j) (ψ p) x) :
    Admissible ψ D (IsoResidue.along D Z A) w j := by
  let S:=atPrime ψ j
  have l:=local_at m.toParameter j
  by_cases t:p∣w
  · exact Or.inl t
  right
  by_cases s:p∣X
  · have a₀ : X=p:=eq_of_monic_of_dvd_of_natDegree_le h monic_X s
      (natDegree_le_of_dvd (j.irreducible.associated_of_dvd prime_X.irreducible s).symm.dvd j.ne_zero)
    left
    exact ⟨0,S.zero_mem,by rw [←a₀,m.main,mul_zero]⟩
  by_cases g:Multiple S (ψ p) (D (ψ p))
  · exact Or.inl g
  right
  have r : H=ψ w*((ψ X)⁻¹)^2 := by
    rw [←e,inv_pow,mul_inv_cancel_right₀ (pow_ne_zero _ m.nz)]
  have r₁ : H∈S:=by rw [r];exact S.mul_mem (image _ _ _) (S.pow_mem (inverse m.inj j s) _)
  have r₂ : H⁻¹∈S:=by
    rw [r,mul_inv,inv_pow,inv_inv]
    exact S.mul_mem (inverse m.inj j t) (S.pow_mem (image _ _ _) _)
  have z:D (ψ p)≠0:=fun q=>g ⟨0,S.zero_mem,by rw [q,mul_zero]⟩
  have i: (D (ψ p))⁻¹∈S:=(l.decide (stableD m j _ l.reg)).resolve_right g
  have o : A∈S:=by obtain ⟨f,rfl⟩:=a;exact image _ _ f
  exact preserve l m.angle (IsoResidue.law m.angle m.scale) (stableD m j)
    (IsoResidue.stable (stableD m j) (stableZ m j) o) r₁ r₂ n z i v b k

end
end Three.TurnPrime
