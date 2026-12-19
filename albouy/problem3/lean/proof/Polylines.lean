import Projection
import Primitive
import JetPulse

/-! The values represented by polynomials on a straight line form
a ring. Every raw phase polynomial has such a representative when
a derivation is affine on the generators. -/
namespace Three
noncomputable section
variable {K E R : Type*} [Field K] [Field E] [Field R]

namespace Jet
open Polynomial
variable (J : Jet E)

def values : Subring E := J.lines.map (evalRingHom 0)

lemma atValue {p : E[X]} (h : p∈J.lines) : p.eval 0∈J.values := ⟨p,h,rfl⟩

lemma affine {x y} (h : J.atPair x y) (d : J.atPair y 0) : x∈J.values := by
  simpa using J.atValue (J.shift_mem h d)

lemma atConstant {x} (h : J.atPair x 0) : x∈J.values := J.affine h J.zero

lemma values_ratios : J.values ≤ J.ratios := by
  rintro x ⟨p,h,rfl⟩
  exact J.line_ratio h

lemma low_product [CharZero E] {x v a b c s : E}
    (hx : J.atPair x v) (hv : J.atPair v a) (ha : J.atPair a 0)
    (nz : a≠0) (hb : b∈J.values) (eq : x*b=c)
    (hc : J.atPair c s) (hs : J.atPair s 0) :
    b=0 := by
  obtain ⟨p,hp,e⟩ := hb
  change p.eval 0=b at e
  have q := J.arc_mem hx hv ha
  have t := J.shift_mem hc hs
  have u : arc x v a*p=C c+C s*X := by
    apply sub_eq_zero.mp
    apply J.initial_zero (J.lines.sub_mem (J.lines.mul_mem q hp) t)
    rw [eval_sub,eval_mul,arc_eval,e,eq,eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero,sub_self]
  by_contra ne
  have np : p≠0 := fun z => ne (by rw [←e,z,eval_zero])
  have nq : arc x v a≠0 := fun z => by simpa [z] using (arc_degree (x:=x) (y:=v) nz)
  have le : (arc x v a*p).natDegree≤1 := by
    rw [u]
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_mul_le).trans (by simp)
  rw [natDegree_mul nq np,arc_degree nz] at le
  omega
end Jet

open MvPolynomial
variable {P : Cover K} {D : Poly K → Poly K} {ψ : Poly K →+* E} {J : Jet E}

def lineJet (d : Law D) (inj : Function.Injective ψ) : Jet E :=
  descend (φ:=ψ) (D:=ψ ∘ D) (d.post ψ) (by
    intro a e
    have z := inj (e.trans (map_zero ψ).symm)
    rw [z,Function.comp_apply,d.zero,map_zero])

def Represents (D : Poly K → Poly K) (ψ : Poly K →+* E) (J : Jet E) :=
  ∀ a, J.atPair (ψ a) (ψ (D a))

lemma lineJet_rep (d : Law D) (inj : Function.Injective ψ) :
    Represents D ψ (lineJet d inj) :=
  fun a => ⟨a,rfl,rfl⟩

lemma Represents.fixed (r : Represents D ψ J) {a} (h : D a=0) : J.atPair (ψ a) 0 := by
  simpa only [h,map_zero] using r a

lemma Represents.affine (r : Represents D ψ J) {a} (h : D (D a)=0) : ψ a∈J.values :=
  J.affine (r a) (r.fixed h)

lemma Chart.on_lines (H : Chart R K P) (r : Represents D ψ J)
    (dc : ∀ t∈P.base, D (C t)=0) (dq : ∀ i, D (D (P.pos i))=0)
    (dv : ∀ i, D (X i)=0) : H.L ≤ J.values.comap ψ :=
  H.induction_L _ (fun a ha => J.atConstant (r.fixed (dc a ha)))
    (fun i => r.affine (dq i)) (fun i => J.atConstant (r.fixed (dv i)))

lemma Chart.scaled_lines (H : Chart R K P) (r : Represents D ψ J)
    (d : Free D P.x P.y) (dc : ∀ t∈P.base, D (C t)=0) {p} (hp : p∈scaled H.L) :
    ψ p∈J.ratios := by
  have sub := H.on_lines r dc (fun i => by rw [d.pos,d.vel]) d.vel
  obtain ⟨a,na,c,h⟩ := hp
  have v : ψ (C a*p) ∈ J.ratios := J.values_ratios (sub h)
  have nz : ψ (C a)≠0 := (map_ne_zero_iff (ψ.comp C) (ψ.comp C).injective).mpr na
  rw [map_mul] at v
  simpa only [inv_mul_cancel_left₀ nz] using
    J.ratios.mul_mem (J.ratio_inv (show ψ (C a)∈J.ratios from J.values_ratios (sub c))) v

#print axioms Jet.low_product
#print axioms Chart.scaled_lines
end
end Three
