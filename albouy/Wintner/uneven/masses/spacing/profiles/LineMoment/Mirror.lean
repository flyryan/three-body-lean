module

public import LineMoment.Close
public import LineMoment.Far

@[expose] public section
noncomputable section
namespace LineMoment
open Four
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}
variable {w : Label → ℝ} {a b c d e f s t : ℝ}

theorem Table.sweep (h : Table m w u v p q a b c d e f) :
    Sweep u v a b c d e f p q := by
  have i:=h.inside 1 0
  have j:=h.outside 1 0
  have k:=h.inside 0 1
  have l:=h.outside 0 1
  simp only [tilt, zero_mul,add_zero,zero_add,one_mul,mul_one,mul_zero] at i j k l
  have n:=h.net i j
  exact ⟨n,h.starts n,h.nonline,k,l⟩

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
  simp only [lift,Matrix.cons_val] at r s
  constructor <;> apply mul_right_cancel₀ (pow_ne_zero 3 n)
  · linear_combination -r
  · linear_combination s

theorem mirror (h : Shape u v p q) (hm : ∀ i,0<m i)
    (g : balance m (weights u v p q) u v p q) :
    v=1 ∧ p=q ∧ m 0=m 3 ∧ m 1=m 2 := by
  obtain ⟨a,b,c,d,e,f,l⟩:=table h hm rfl g
  obtain ⟨eq,i,_,j,pq⟩:=l.sweep.reflect
  exact ⟨eq,pq,l.mass_match eq pq.symm i j⟩

end LineMoment
