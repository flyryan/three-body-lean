module

public import LinePencil.Scale

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical
variable {u v p q : ℝ} {m w : Label → ℝ} {a b c d e f : ℝ}

open Strait Beam
def X (u v : ℝ) : Label→ℝ := ![0,1,1+u,1+u+v]
def Y (u v : ℝ) : Label→ℝ := ![0,0,xp u v,xq u v]

def piece (m x y : Label→ℝ) (n : ℕ) (i j : Label) :=
  pull m x i j*rel x y i j^n

variable {x y : Label→ℝ}

lemma directed_pair {s L g h : ℝ} {i j : Label} (n : ℕ)
    (hf : x j-x i=g) (hg : 0<g) (hd : y j-y i=h) (eq : g*L=s) :
    s^(2+n)*piece m x y n i j=m j*(L^2*(L*h)^n) ∧
    s^(2+n)*piece m x y n j i= -(m i*(L^2*(L*h)^n)) := by
  have fx : x i-x j= -g:=by linear_combination -hf
  have fy : y i-y j= -h:=by linear_combination -hd
  have a : s^2*((g⁻¹)^3*g)=L^2:=by rw [←eq];field_simp
  have b : s*(h/g)=L*h:=by rw [←eq];field_simp
  simp only [piece,rel,pull,hf,fx,hd,fy,abs_neg,neg_div_neg_eq,abs_of_pos hg,
    pow_add,←b,mul_pow]
  constructor
  · linear_combination m j*s^n*(h/g)^n*a
  · linear_combination -m i*s^n*(h/g)^n*a

lemma zero_part (n : ℕ) (i : Label) : piece m x y n i i=0:=by simp [piece,pull]

lemma particle (n : ℕ) (i : Label) :
    moment m x y n i=piece m x y n i 0 + piece m x y n i 1 +
    piece m x y n i 2 + piece m x y n i 3 := by
  unfold moment mean Label
  rw [Fin.sum_univ_four]
  rfl

end LinePencil
