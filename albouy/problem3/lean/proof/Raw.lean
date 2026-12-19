import Chart
import Mathlib.Algebra.MvPolynomial.Funext

/-! A free derivative already forces algebraic independence of the
positions over its constants, because the velocities are indeterminates.
The full two-layer polynomial chart is therefore injective. -/
namespace Three.Chart
noncomputable section
open MvPolynomial
variable {K R : Type*} [Field K] [Field R] {P : Cover K}
variable (H : Chart R K P)

def atQ : Poly R →+* K := eval₂Hom H.e (pack P.x P.y)

lemma baseKilled {D : Poly K → Poly K} (dc : ∀ t ∈ P.base, D (C t)=0)
    (t : R) : D (C (H.e t))=0 := dc _ (by rw [←H.base]; exact ⟨_,rfl⟩)

lemma step {D : Poly K → Poly K} (d : Free D P.x P.y) (j : Idx) :
    D (C (pack P.x P.y j))=X j := by
  cases j with
  | inl i => exact d.posX i
  | inr i => exact d.posY i

lemma constant_map {D : Poly K → Poly K} (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0) (p : Poly R) :
    D (MvPolynomial.map H.e p)=0 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [map_C,H.baseKilled dc]
  | add p q hp hq => rw [map_add,d.rule.add,hp,hq,add_zero]
  | mul_X p j hp => rw [map_mul,map_X,prodD d.rule,hp,d.vel,zero_mul,mul_zero,add_zero]

lemma shift_expression {E : Type*} [Field E] (ψ : Poly K →+* E) (J : Jet E)
    {D : Poly K → Poly K} (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0)
    (jet : ∀ q, J.atPair (ψ q) (ψ (D q))) (p : Poly R) :
    ∃ f ∈ J.lines, Polynomial.eval 0 f=ψ (C (H.atQ p)) ∧
      Polynomial.eval 1 f=ψ (eval₂Hom (C.comp H.e) (fun j => C (pack P.x P.y j)+X j) p) := by
  unfold atQ
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : J.atPair (ψ (C (H.e a))) 0 := by simpa [H.baseKilled dc] using jet (C (H.e a))
    exact ⟨_,J.c_mem hc,by rw [Polynomial.eval_C,eval₂Hom_C],by rw [Polynomial.eval_C,eval₂Hom_C];rfl⟩
  | add p q hp hq =>
    obtain ⟨f,mf,zf,of'⟩ := hp
    obtain ⟨g,mg,zg,og⟩ := hq
    exact ⟨f+g,J.lines.add_mem mf mg,by simp only [Polynomial.eval_add,zf,zg,map_add],
      by simp only [Polynomial.eval_add,of',og,map_add]⟩
  | mul_X p j hp =>
    obtain ⟨f,mf,zf,of'⟩ := hp
    have x : J.atPair (ψ (C (pack P.x P.y j))) (ψ (X j)) := by
      rw [←step d j]
      exact jet _
    have v : J.atPair (ψ (X j)) 0 := by simpa [d.vel] using jet (X j)
    refine ⟨_,J.lines.mul_mem mf (J.shift_mem x v),?_,?_⟩
    · simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
        mul_zero,add_zero,zf,map_mul,eval₂Hom_X']
    · simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
        mul_one,of',map_mul,map_add,eval₂Hom_X']

lemma atQ_injective [CharZero K] {D : Poly K → Poly K} (d : Free D P.x P.y)
    (dc : ∀ t ∈ P.base, D (C t)=0) : Function.Injective H.atQ := by
  let E := FractionRing (Poly K)
  let ψ := algebraMap (Poly K) E
  have inj : Function.Injective ψ := IsFractionRing.injective _ _
  let : CharZero E := ⟨by
    intro m n e
    have g : (ψ.comp C) (m:K)=(ψ.comp C) (n:K) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=K) ((ψ.comp C).injective g)⟩
  have ker (q) : ψ q=0 ↔ (0 : Poly K)∣q := by rw [map_eq_zero_iff ψ inj,zero_dvd_iff]
  have stable : (0 : Poly K) ∣ D 0 := by rw [d.rule.zero]
  let J := quotientJet ker d stable
  have j (q) : J.atPair (ψ q) (ψ (D q)) := ⟨q,rfl,rfl⟩
  intro p q e
  obtain ⟨f,mf,zf,of'⟩ := H.shift_expression ψ J d dc j p
  obtain ⟨g,mg,zg,og⟩ := H.shift_expression ψ J d dc j q
  have fg := sub_eq_zero.mp (J.initial_zero (J.lines.sub_mem mf mg)
    (by rw [Polynomial.eval_sub,zf,zg,e,sub_self]))
  let S : Poly K →+* Poly K := eval₂Hom C (fun j => X j-C (pack P.x P.y j))
  let T : Poly R →+* Poly K := eval₂Hom (C.comp H.e) (fun j => C (pack P.x P.y j)+X j)
  have undo (r : Poly R) : S (T r)=MvPolynomial.map H.e r := by
    induction r using MvPolynomial.induction_on with
    | C a => simp only [T,S,eval₂Hom_C,map_C,RingHom.comp_apply]
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul,map_X]
      simp only [S,T,eval₂Hom_X',map_add,eval₂Hom_C,add_sub_cancel]
  have e' : T p=T q := inj (of'.symm.trans ((congrArg (Polynomial.eval 1) fg).trans og))
  apply MvPolynomial.map_injective H.e H.e.injective
  rw [←undo,←undo,e']

lemma eval_comm (v : Idx → R) (p : Raw R) :
    H.atQ (MvPolynomial.map (eval v) p)=eval (H.e ∘ v) (H.lift p) := by
  induction p using MvPolynomial.induction_on with
  | C p =>
    rw [map_C,lift_C]
    unfold atQ
    rw [eval₂Hom_C]
    induction p using MvPolynomial.induction_on with
    | C a => rw [map_C,eval_C,eval_C]
    | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,map_mul,map_mul,map_X,eval_X,eval_X,hp];rfl
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,map_X,lift_X,eval_C,hp]
    exact congrArg _ (eval₂Hom_X' _ _ _)

theorem injective [CharZero K] [Infinite R] {D : Poly K → Poly K}
    (d : Free D P.x P.y) (dc : ∀ t ∈ P.base, D (C t)=0) :
    Function.Injective H.lift := by
  intro p q e
  apply MvPolynomial.ext
  intro m
  apply MvPolynomial.funext
  intro v
  have ev : MvPolynomial.map (eval v) p=MvPolynomial.map (eval v) q :=
    H.atQ_injective d dc (by rw [H.eval_comm,H.eval_comm,e])
  rw [←coeff_map,←coeff_map,ev]

#print axioms injective
end
end Three.Chart
