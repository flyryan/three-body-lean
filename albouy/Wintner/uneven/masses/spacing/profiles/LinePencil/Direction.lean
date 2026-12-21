module

public import LinePencil.First
public import LinePencil.Chart

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical
variable {u v p q : ℝ} {m w : Label → ℝ} {a b c d e f : ℝ}

lemma factor :
    pairing (weights u v p q) u v p q (B u v) (C u v) (D u v) (E u v) (F u v)=
    v*p*q*(p*xq u v-q*xp u v) := by
  simp only [pairing,weights,xq,xp,E,F,Matrix.cons_val]
  ring

lemma direction_scaled (l : Net u v a b c d e f) :
    A u v*pairing w u v p q b c d e f =
      a*pairing w u v p q (B u v) (C u v) (D u v) (E u v) (F u v) := by
  unfold pairing
  linear_combination w 1*w 2*u*p*l.middle_ratio + w 2*w 3*v*(q-p)*l.last_ratio +
    w 0*w 2*(1+u)*p*l.left_ratio + w 1*w 3*(u+v)*q*l.right_ratio +
    w 0*w 3*(1+u+v)*q*l.long_ratio

theorem Table.mass_match (h : Table m w u v p q a b c d e f)
    (eq : v=1) (eq' : q=p) (hb : b=0) (hf : f=0) :
    m 0=m 3 ∧ m 1=m 2 := by
  subst v q
  have n : p≠0:=h.nonline.elim id id
  have y : w= ![p,-p,-p,p] := by
    rw [h.cof]
    simp only [weights,show (u+1)*p-u*p=p by ring,
      show (1+u)*p-(1+u+1)*p= -p by ring]
  have r:=h.f03
  have s:=h.b12
  rw [y,hf,mul_zero] at r
  rw [y,hb,mul_zero] at s
  simp only [LineMoment.lift,Matrix.cons_val] at r s
  constructor <;> apply mul_right_cancel₀ (pow_ne_zero 3 n)
  · linear_combination -r
  · linear_combination s

namespace Table
variable (h : Table m w u v p q a b c d e f)
include h

lemma ends : a≠0 ∧ c≠0 := by
  have l:=h.opposite
  have n:=h.starts l
  refine ⟨n,fun e=>mul_ne_zero (negative l.hu l.hv).ne n ?_⟩
  rw [←l.last_ratio,e,mul_zero]

lemma active : w 0≠0 ∧ w 1≠0 ∧ w 2≠0 ∧ w 3≠0 := by
  have r:=h.a01
  have s:=h.c23
  have n:=h.ends.1
  have k:=mul_ne_zero (pow_ne_zero 4 h.hv.ne') h.ends.2
  rw [one_pow,one_mul] at r
  simp only [LineMoment.lift,Matrix.cons_val] at r s
  refine ⟨fun e=>k ?_,fun e=>k ?_,fun e=>n ?_,fun e=>n ?_⟩
  · simpa only [e,mul_zero,zero_mul,sub_zero] using s.symm
  · simpa only [e,mul_zero,zero_mul,sub_zero] using s.symm
  · simpa only [e,mul_zero,zero_mul,sub_zero] using r.symm
  · simpa only [e,mul_zero,zero_mul,sub_zero] using r.symm

lemma direction : p*xq u v=q*xp u v := by
  have l:=h.active
  rw [h.cof] at l
  simp only [weights,Matrix.cons_val,neg_ne_zero] at l
  have h₀:=direction_scaled (p:=p) (q:=q) (w:=w) h.opposite
  rw [h.product,mul_zero,h.cof,factor] at h₀
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp h₀.symm).resolve_left h.ends.1)).resolve_left
      (mul_ne_zero (mul_ne_zero h.hv.ne' l.2.2.2) l.2.2.1))

lemma symmetric (e₁ : v=1) : p=q ∧ m 0=m 3 ∧ m 1=m 2 := by
  have s:=h.opposite.mirrors e₁
  have n : xp u v=xq u v:=by
    rw [e₁]
    unfold xp xq F B C D A L R K
    ring
  have g:=h.direction
  rw [←n] at g
  have eq:=mul_right_cancel₀ (steeper h.hu h.hv).ne g
  exact ⟨eq,h.mass_match e₁ eq.symm s.1 s.2.2⟩

end Table

end LinePencil
