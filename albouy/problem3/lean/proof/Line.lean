import Meet
import Shift
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Linking the two-time incidence test to nonsquareness on free lines. -/
namespace Three
noncomputable section
open Polynomial
variable {F : Type*} [Field F]

def qline (x u : V F) : F[X] :=
  C (u ⋆₃ u)*X^2+C (2*(x ⋆₃ u))*X+C (x ⋆₃ x)

lemma qeval (x u : V F) (t : F) : (qline x u).eval t=lengthAt x u t := by
  simp [qline,length_expand]

lemma qzero (x u : V F) : (qline x u).eval 0=x ⋆₃ x := by
  simp [qline]

lemma qmem {x u : V F} (J : Jet F) (hx : J.vec x u) (hu : J.vec u 0) :
    qline x u ∈ J.lines := by
  let p (i : Fin 3) := C (x i)+C (u i)*X
  have hp (i) : p i*p i ∈ J.lines :=
    J.lines.mul_mem (J.shift_mem (hx i) (hu i)) (J.shift_mem (hx i) (hu i))
  have e : qline x u=p 0*p 0+p 1*p 1+p 2*p 2 := by
    simp only [p,qline,dot3,map_add,map_mul,map_ofNat]
    ring
  rw [e]
  exact J.lines.add_mem (J.lines.add_mem (hp 0) (hp 1)) (hp 2)

lemma root_odd {p r a b : F[X]} {t : F} (hp : p.eval t=0)
    (np : (derivative p).eval t ≠ 0) (nb : b≠0)
    (e : a*a=p*r*(b*b)) : r.eval t=0 := by
  induction hk : b.natDegree using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
    have ha : a.eval t=0 := by
      have q := congrArg (eval t) e
      simp only [eval_mul,hp,zero_mul,mul_eq_zero,or_self] at q
      exact q
    by_cases bz : b.eval t=0
    · obtain ⟨m,hm⟩ := dvd_iff_isRoot.mpr (show IsRoot a t from ha)
      obtain ⟨n,hn⟩ := dvd_iff_isRoot.mpr (show IsRoot b t from bz)
      have nz : n≠0 := fun en => nb (by rw [hn,en,mul_zero])
      have dk : n.natDegree < k := by
        rw [←hk,hn,natDegree_mul (X_sub_C_ne_zero t) nz,natDegree_X_sub_C]
        omega
      refine ih n.natDegree dk (a:=m) nz ?_ rfl
      apply mul_left_cancel₀ (mul_ne_zero (X_sub_C_ne_zero t) (X_sub_C_ne_zero t))
      rw [hm,hn] at e
      linear_combination e
    · have eq := congrArg (fun f : F[X] => (derivative f).eval t) e
      simp only [derivative_mul,eval_add,eval_mul,hp,ha,mul_zero,zero_mul,add_zero] at eq
      exact (mul_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_right
        (mul_ne_zero bz bz))).resolve_left np

def Good (x u : V F) : Prop :=
  x ⋆₃ x ≠ 0 ∧ u ⋆₃ u ≠ 0 ∧ (x ⋆₃ u)^2-(u ⋆₃ u)*(x ⋆₃ x) ≠ 0

variable [CharZero F]

lemma qsimple {x u : V F} {t : F} (nd : Good x u) (h : lengthAt x u t=0) :
    (derivative (qline x u)).eval t ≠ 0 := by
  intro bad
  rw [length_expand] at h
  simp [qline,derivative_pow] at bad
  apply nd.2.2
  apply mul_left_cancel₀ (show (2:F) ≠ 0 by norm_num)
  linear_combination (u ⋆₃ u*t+x ⋆₃ u)*bad-2*(u ⋆₃ u)*h

lemma qroots [IsAlgClosed F] {x u : V F} (nd : Good x u) :
    ∃ t s : F, t ≠ 0 ∧ s ≠ 0 ∧ t≠s ∧ lengthAt x u t=0 ∧ lengthAt x u s=0 := by
  have nz := nd.2.1
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    ((x ⋆₃ u)^2-(u ⋆₃ u)*(x ⋆₃ x)) (show 0 < 2 by decide)
  have nt (t : F) (h : lengthAt x u t=0) : t≠0 := by
    rintro rfl
    exact nd.1 (by simpa [lengthAt] using h)
  let t := (z-x ⋆₃ u)/(u ⋆₃ u)
  let s := (-z-x ⋆₃ u)/(u ⋆₃ u)
  have et : lengthAt x u t=0 := by
    rw [length_expand]
    dsimp [t]
    field_simp
    linear_combination hz
  have es : lengthAt x u s=0 := by
    rw [length_expand]
    dsimp [s]
    field_simp
    linear_combination hz
  refine ⟨t,s,nt t et,nt s es,?_,et,es⟩
  intro h
  have eq := (div_left_inj₀ nz).mp h
  have z0 : z=0 := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by norm_num)
    linear_combination eq
  exact nd.2.2 (by rw [←hz,z0];ring)

/-- A single selected pair and an optional product of other squared
distances. At any root of the second factor, one of the complementary
label directions must vanish. -/
lemma square_obstruction [IsAlgClosed F] {x y u w g h : V F} {r : F[X]} {J : Jet F}
    (xy : x ×₃ y ≠ 0) (good : Good x u)
    (hx : J.vec x u) (hu : J.vec u 0)
    (mr : r ∈ J.lines)
    (capture : ∀ t : F, r.eval t=0 → ∃ b : F,
      (∀ K : Jet F, K.atPair b 0) ∧ y+b • x ≠ 0 ∧ lengthAt (y+b • x) (w+b • u) t=0)
    (tan : ∀ b c, (∀ K : Jet F, K.atPair b 0) → (∀ K : Jet F, K.atPair c 0) →
       Tangents x y u w g h b c)
    {z : F} (mz : z ∈ J.ratios) (eq : x ⋆₃ x * r.eval 0=z*z) : False := by
  obtain ⟨a,d,nd,ee⟩ := J.square_on_line (J.lines.mul_mem (qmem J hx hu) mr) mz
    (by rw [eval_mul,qzero,eq])
  have both (t : F) (et : lengthAt x u t=0) :=
    capture t (root_odd ((qeval x u t).trans et) (qsimple good et) nd ee)
  obtain ⟨t,s,nt,ns,ne,et,es⟩ := qroots good
  obtain ⟨b,hb,nb,eb⟩ := both t et
  obtain ⟨c,hc,_,ec⟩ := both s es
  exact two_meetings xy nb good.2.1 (tan b c hb hc) nt ns ne et es eb ec

#print axioms square_obstruction
end
end Three
