import LockSmall
import OpenEmbedFinal

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! Change the origin and unit of the clock. The constant field can
be larger than the algebraic closure of the embedded real numbers. -/

variable {k : ℝ →+* E} {h p q U V A W C Z m n : ℝ}

lemma enlarge [IsAlgClosed E] (base : ExitLift.Clock k D t)
    (L : OpenEmbed.Rel k t x) (mn : m≠0)
    (d : s=(t+k n)/k m) (rr : r^2=s^2+1)
    (fh : h≠0) (fu : U≠0) (fv : V≠0) (fw : W≠0) (fc : C≠0)
    (e : k m * D x=body s r (k h) (k p) (k q) (k U) (k V) (k A) (k W) (k C) (k Z)) :
    p=0 ∧ q=0 := by
  let F:=LineFlex.constants base.law
  have : IsAlgClosed F:=LineGaps.closed base.law
  let j : ℝ →+* F:=k.codRestrict F base.real
  have f : ∀ c,D (F.subtype c)=0:=fun c=>c.property
  obtain ⟨b,M⟩:=LinePlaces.variable_map base.law base.step f
  have z:=OpenEmbed.algebraic (k:=j) M L
  have l:=logD_law base.law (k m)
  have N:=(map_ne_zero_iff _ k.injective).mpr mn
  have t₀ : logD D (k m) s=1 := by
    rw [logD,d,div_eq_mul_inv,prodD base.law,base.law.add,base.step,
      LineResidue.inv base.law N,base.real,base.real]
    simp [N]
  have f₀ : ∀ c,logD D (k m) (F.subtype c)=0 := by intro c;rw [logD,f,mul_zero]
  obtain ⟨J,R⟩:=LinePlaces.variable_map l t₀ f₀
  have h₀ : j h ^ 2+1≠0 := by
    have b : h^2+1≠0:=by positivity
    simpa only [map_add,map_pow,map_one] using (map_ne_zero_iff _ j.injective).mpr b
  have Q : b.fieldRange=J.fieldRange :=
    affine (b₀:=j n) (k:=j m) M R ((map_ne_zero_iff _ j.injective).mpr mn) d
  rw [Q] at z
  have J₁ {u : ℝ} (a : u≠0) := (map_ne_zero_iff _ j.injective).mpr a
  obtain ⟨z₁,z₂⟩:=smallField (p:=j p) (q:=j q) (A:=j A) (Z:=j Z) R l t₀ f₀ z rr
    h₀ (J₁ fh) (J₁ fu) (J₁ fv) (J₁ fw) (J₁ fc) e
  exact ⟨(map_eq_zero_iff _ j.injective).mp z₁,(map_eq_zero_iff _ j.injective).mp z₂⟩

lemma lift (base : ExitLift.Clock k D t)
    (L : OpenEmbed.Rel k t x) (mn : m≠0)
    (d : s=(t+k n)/k m) (rr : r^2=s^2+1)
    (fh : h≠0) (fu : U≠0) (fv : V≠0) (fw : W≠0) (fc : C≠0)
    (e : k m * D x=body s r (k h) (k p) (k q) (k U) (k V) (k A) (k W) (k C) (k Z)) :
    p=0 ∧ q=0 := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨T,a,g⟩:=extend_rule i.injective (base.law.post i)
  have b : ∀ z,T (i z)=i (D z):=g
  have c : ExitLift.Clock (i.comp k) T (i t):=
    ⟨a,by rw [b,base.step,map_one],by intro j;rw [RingHom.comp_apply,b,base.real,map_zero]⟩
  refine enlarge (p:=p) (q:=q) (A:=A) (Z:=Z) (n:=n) (r:=i r) (s:=i s)
    c (L.map i) mn ?_ ?_ fh fu fv fw fc ?_
  · rw [d,map_div₀,map_add];rfl
  · rw [←map_pow,rr,map_add,map_one,map_pow]
  · rw [b,RingHom.comp_apply,←map_mul,e,map_body];rfl

end
end Three.Locked
