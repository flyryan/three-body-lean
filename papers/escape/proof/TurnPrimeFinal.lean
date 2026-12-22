import TurnPrimeProducts

/-! Every multiplicative invariant on the allowed factors holds for the full logarithmic term. -/
namespace Three.TurnPrime
noncomputable section
open TurnField LineField ZPlane LogPole LinePole Locus Polynomial
variable {K E : Type*} [Field K] [CharZero K] [Field E] [CharZero E] {ψ : K[X] →+* E}
  {D Z Y : E → E} {d : K → K} {S : Subring E} {p w : K[X]}
  {u x y H A L : E}


variable (m : Swap ψ D Z d) (a : A∈ψ.range) (n : H≠0) (e : H*(ψ X)^2=ψ w)
  {P : E → Prop} (l : Products ψ P)
  (one : ∀ p : K[X],∀ j : Prime p,p.Monic →
    Admissible ψ D (IsoResidue.along D Z A) w j → P (ψ p))

include m a n e l one

theorem numerator {q : K[X]} (k : x≠0) (v : D L=H*ratio (IsoResidue.along D Z A) x)
    (c : IsRelPrime p q) (h : x*ψ q=ψ p) (p₀ : p≠0) : P (ψ p) := by
  apply l.poly m.inj p₀
  intro f j o g
  apply one f j o
  apply factor m j o a n e k v
  have t : ¬ f∣q:=fun u=>j.not_isUnit (c g u)
  obtain ⟨b,rfl⟩:=g
  refine ⟨_,(atPrime ψ j).mul_mem (image ψ j b) (inverse m.inj j t),?_⟩
  rw [←mul_assoc,←map_mul,←h,mul_inv_cancel_right₀ (nz m.inj t)]

theorem classify (k : x≠0) (v : D L=H*ratio (IsoResidue.along D Z A) x) : P x := by
  obtain ⟨p,q,p₀,q₀,b,h⟩:=TurnPrime.reduced m.toParameter k
  have j := numerator m a n e l one k v b h p₀
  have r : D (-L)=H*ratio (IsoResidue.along D Z A) x⁻¹:=by
    have t:=LinePole.product (IsoResidue.law (A:=A) m.angle m.scale) k (inv_ne_zero k)
    rw [mul_inv_cancel₀ k,show ratio (IsoResidue.along D Z A) 1=0 by
      rw [ratio,(IsoResidue.law m.angle m.scale).one,zero_div]] at t
    rw [m.angle.neg,v]
    linear_combination H*t
  have y:=numerator m a n e l one (inv_ne_zero k) r b.symm
    (by rw [←h,inv_mul_cancel_left₀ k]) q₀
  have u:=(map_ne_zero_iff _ m.inj).mpr q₀
  have f:=l.divide ((map_ne_zero_iff _ m.inj).mpr p₀) u j y
  rwa [←h,mul_div_cancel_right₀ _ u] at f

end
end Three.TurnPrime
