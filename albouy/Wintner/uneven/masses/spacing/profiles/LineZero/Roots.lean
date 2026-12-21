module

public import LineZero.Opposite

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep LineBasis


private lemma quadratic {a b c d x : ℝ} (h : c<0) (p : 0<fan2 a b c d x) :
    ∃ y z,y≠z ∧ fan2 a b c 1 y=0 ∧ fan2 a b c 1 z=0 := by
  let e:=b-a-c
  have u : 0<d^2*(e^2-4*c*a):=by
    have i:=mul_neg_of_neg_of_pos h p
    unfold fan2 at i
    unfold e
    linear_combination 4*i+sq_nonneg ((b-a-c)*d+2*c*x)
  have s : 0<e^2-4*c*a:=pos_of_mul_pos_right u (sq_nonneg d)
  have j:=Real.sq_sqrt s.le
  have f (w : ℝ) (r : w^2=e^2-4*c*a) :
      fan2 a b c 1 ((-e+w)/(2*c))=0 := by
    unfold fan2
    change a*1^2+e*1*((-e+w)/(2*c))+c*((-e+w)/(2*c))^2=0
    field_simp [h.ne]
    linear_combination r
  refine ⟨_,_,?_,f _ j,f (-Real.sqrt (e^2-4*c*a)) (by rw [neg_sq,j])⟩
  intro y
  have r : -e+Real.sqrt (e^2-4*c*a) = -e+ -Real.sqrt (e^2-4*c*a) :=
    (div_left_inj₀ (mul_ne_zero two_ne_zero h.ne)).mp y
  linarith [Real.sqrt_pos.mpr s]

lemma two_roots (p : ∀ i,0<m i) (s : 2<u) (r : u<v) (h : Balanced m u v l) :
    ∃ y z,y≠z ∧ admits m u v y ∧ admits m u v z := by
  have i:=interior (p 0) s r h
  rw [bend_interp] at i
  obtain ⟨y,z,n,e,f⟩:=quadratic (tip_negative (p 3) s r) i
  exact ⟨y,z,n,bend_interp.trans e,bend_interp.trans f⟩

lemma independent (d : t≠s) : bracket (sites u v) (shape 1 t) (shape 1 s)≠0 := by
  rw [bracket_eq]
  change (2-0)*((1-0)*(s-0)-(t-0)*(1-0))+(u-0)*((t-0)*(0-0)-(0-0)*(s-0))+
    (v-0)*((0-0)*(1-0)-(1-0)*(0-0))≠0
  intro e
  apply d
  linear_combination -e/2

end LineZero
