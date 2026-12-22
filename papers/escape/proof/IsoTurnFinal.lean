import IsoTurnPolar

/-! Unequal masses force equal inverse cubes. Otherwise the velocity spans are perpendicular. -/
namespace Three.IsoTurn
noncomputable section
open IsoBinet
variable {E : Type} [Field E] {F : E → E} {B H U W : V E}
  {s q t x r M κ j : E}


variable (a : Frame F B H U W s q t x)
include a

theorem Frame.rigid [LinearOrder E] [IsStrictOrderedRing E]
    (roots : Umbilic.Roots E) (k : t≠0) (a₁ : 1-t^2≠0)
    (m : M≠0) (m₀ : F M=0) (k₀ : F κ=0) (k₁ : 1+κ≠0) (k₂ : 10+κ≠0)
    (b : r≠0) (c : x^2+H ⋆₃ H=4*r^2)
    (g : x^3*(q-s)=M*(1-(x/r)^3))
    (f : x^3*s= -M*(1+κ*(x/r)^3)) : q=s := by
  by_contra z
  have l:=sub_ne_zero.mpr z
  have p : 0<spinSq B U := Umbilic.pos (a.transverse k l)
  obtain ⟨j,h⟩:=roots _ p
  rw [←sq] at h
  have n : j≠0:=fun u=> p.ne' (h.symm.trans (by rw [u];ring))
  have jj:=a.spin h n
  have y : F (M/j^2)=0 := by
    rw [divided a.law (a:=j^2) (by rw [sq,prodD a.law,jj];ring) (pow_ne_zero _ n),m₀,zero_div]
  have o:=IsoBinet.rigid (angle_law a.law x j) (angle_fixed a.fixed) (angle_fixed k₀)
    (angle_fixed y) a₁ k₁ k₂ (div_ne_zero m (pow_ne_zero 2 n)) (a.curve h n k)
    (a.vertical h n k) (a.radial_law h n k g) (a.acceleration_law h n f) (a.side_law h n k b c)
  have e:=a.gap h n k
  rw [o,mul_zero] at e
  exact (mul_ne_zero (neg_ne_zero.mpr l) (pow_ne_zero 4 a.nx)) e.symm

theorem Frame.orthogonal [CharZero E] (k : t=0) (d : q≠s) :
    U ⋆₃ H=0 ∧ B ⋆₃ W=0 ∧ U ⋆₃ W=0 := by
  have e:=a.second
  rw [k,neg_zero,zero_mul,zero_mul] at e
  have w:=(mul_eq_zero.mp e).resolve_left two_ne_zero
  have l:=a.second_rate
  rw [w,a.law.zero,k,zero_mul,zero_mul,add_zero] at l
  have v:=(mul_eq_zero.mp l.symm).resolve_left (sub_ne_zero.mpr d)
  exact ⟨v,by rw [a.first,v,neg_zero],w⟩

end
end Three.IsoTurn
