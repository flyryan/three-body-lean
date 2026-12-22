import LockModel
import LockBranch

namespace Three.Locked
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial
  LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {t x y z s r w u v : E} {a b c d : K}

/-! A term with no residue, even after multiplication by a coefficient
whose first two derivatives are regular. This condition is used only
over a root of s²+1 and for terms linear in the odd radical. -/

def Silent (P : LineValue.Point K E) (D : E → E) (t x : E) : Prop :=
  ∀ w, Two P D w → Reads P D t (w*x) 0

omit [CharZero K] [CharZero E]

lemma Silent.read (h : Silent P D t x) (l : Law D) : Reads P D t x 0 := by
  simpa only [one_mul] using h 1 (Two.one P l)

lemma Silent.reg (h : x ∈ P.S) (e : Value P t 0) (l : Law D) : Silent P D t x :=
  fun _ hw => Reads.regular l e (P.S.mul_mem hw.reg h)

lemma Silent.add (h : Silent P D t x) (g : Silent P D t y) (l : Law D) :
    Silent P D t (x+y) := by
  intro w k
  rw [mul_add]
  exact (h w k).append (g w k) l

lemma Silent.sub (h : Silent P D t x) (g : Silent P D t y) (l : Law D) :
    Silent P D t (x-y) := by
  intro w k
  rw [mul_sub]
  simpa only [sub_zero] using (h w k).sub (g w k) l

lemma Silent.mul (h : Silent P D t x) (g : Two P D y) (l : Law D) :
    Silent P D t (y*x) := by
  intro w k
  rw [←mul_assoc]
  exact h _ (k.mul g l)

lemma Silent.div (h : Silent P D t x) (g : Two P D y) (l : Law D)
    (v : Value P y b) (n : b≠0) : Silent P D t (x/y) := by
  rw [div_eq_mul_inv,mul_comm]
  exact h.mul (g.inv l v n) l

lemma Two.num (P : LineValue.Point K E) (l : Law D) (c : ∀ b,D (P.i b)=0) (n : ℕ) :
    Two P D (n:E) := by
  simpa only [map_natCast] using Two.const P l c (n:K)

lemma Two.leaf (m : Two P D r⁻¹) (j : Two P D s)
    (jp : Two P D x) (jq : Two P D y) (ju : Two P D u) (jv : Two P D v)
    {A B C Z : E} (ja : Two P D A) (jb : Two P D B) (jc : Two P D C) (jz : Two P D Z)
    (l : Law D) (three : Two P D 3) :
    Two P D (Locked.leaf s r x y u v A B C Z) := by
  simp only [Locked.leaf,part,div_eq_mul_inv,←inv_pow]
  repeat' first | assumption | apply Two.add | apply Two.mul | apply Two.neg | apply Two.pow

lemma Two.rinv (h : Value P r a) (n : a≠0) (l : Law D)
    (e : D r=s/r) (d : D s=1) (g : s∈P.S) : Two P D r⁻¹ := by
  have j : D r∈P.S := by rw [e,div_eq_mul_inv]; exact P.S.mul_mem g (h.unit n)
  have z : D (D r)∈P.S := by
    rw [e,div_eq_mul_inv,prodD l,d,LineResidue.inv l (h.ne n)]
    exact P.S.add_mem (P.S.mul_mem P.S.one_mem (h.unit n))
      (P.S.mul_mem g (P.S.mul_mem (P.S.neg_mem j) (P.S.pow_mem (h.unit n) 2)))
  exact Two.inv ⟨h.reg,j,z⟩ l h n

end
end Three.Locked
