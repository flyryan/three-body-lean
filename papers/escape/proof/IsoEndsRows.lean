import IsoReadFinal

/-! Two end charts and the regular part of their coefficients. -/
namespace Three.IsoEnds
noncomputable section
open LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoRead
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {H : E → E} {z L : E} {e l X Y : K}


def qᵢ : Row K := ⟨1,-3,2,1,-5,2⟩
def pᵢ : Row K := ⟨-1,2,0,-1,2,-2⟩
def tᵢ (e z : K) : Row K := ⟨0,0,0,-8+8*z^2,-e-16+32*z^2,2*(1-z^2)*(-16+64*z^3)⟩

def q₀ : Row K := ⟨-1,4,-3,-8,56,-128⟩
def p₀ (e : K) : Row K := ⟨1,-3,2,8,-40-e,128⟩
def t₀ (z : K) : Row K := ⟨0,0,0,1-z^2,-1-2*z^2,2*(1-z^2)*(16-z^3)⟩

abbrev Large (P : LineValue.Point K E) (H : E → E) (z L : E) (e : K) :=
  Eqn P H z L qᵢ pᵢ (tᵢ (P.i e) z)

abbrev SmallEnd (P : LineValue.Point K E) (H : E → E) (z L : E) (e : K) :=
  Eqn P H z L q₀ (p₀ e) (t₀ z)

theorem large_values (v : Value P z 0) (e : K) :
    Values P (tᵢ (P.i e) z) (tᵢ e 0) := by
  have a:=v.pow 2
  have b:=v.pow 3
  refine ⟨P.zero,P.zero,P.zero,?_,?_,?_⟩
  · simpa only [tᵢ,t₀,Nat.cast_ofNat] using (P.nat 8).neg.add ((P.nat 8).mul a)
  · simpa only [tᵢ,t₀,Nat.cast_ofNat] using (((P.const e).neg.sub (P.nat 16)).add ((P.nat 32).mul a))
  · simpa only [tᵢ,t₀,Nat.cast_ofNat] using ((P.nat 2).mul (P.one.sub a)).mul ((P.nat 16).neg.add ((P.nat 64).mul b))

theorem small_values (v : Value P z 0) :
    Values P (t₀ z) (t₀ 0) := by
  refine ⟨P.zero,P.zero,P.zero,P.one.sub (v.pow 2),?_,?_⟩
  · simpa only [tᵢ,t₀,Nat.cast_ofNat] using P.one.neg.sub ((P.nat 2).mul (v.pow 2))
  · simpa only [tᵢ,t₀,Nat.cast_ofNat] using ((P.nat 2).mul (P.one.sub (v.pow 2))).mul ((P.nat 16).sub (v.pow 3))

end
end Three.IsoEnds
