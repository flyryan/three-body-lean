module

public import LineRadial.Model

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} {A : Type} [CommRing A]

def Agree (n : ℕ) (x y : A⟦X⟧) : Prop := ∀ j, j≤n → coeff j x=coeff j y

variable {n : ℕ}

lemma Agree.mul {a b c d : A⟦X⟧} (h : Agree n a b) (k : Agree n c d) :
    Agree n (a*c) (b*d) := by
  intro j small
  rw [times,times,cv,cv]
  apply sum_congr rfl
  intro i hi
  have:=mem_range.mp hi
  simp only [row,h i (by omega),k (j-i) (by omega)]

lemma Agree.same (a : A⟦X⟧) : Agree n a a := fun _ _=>rfl

lemma Agree.add {a b c d : A⟦X⟧} (h : Agree n a b) (k : Agree n c d) :
    Agree n (a+c) (b+d) := by
  intro j small
  rw [map_add,map_add,h j small,k j small]

lemma Agree.quad {a b : A⟦X⟧} (h : Agree n a b) :
    Agree n (a^2) (b^2) := by rw [pow_two,pow_two];exact h.mul h

lemma Agree.invert {a b f g : K⟦X⟧} (h : Agree n a b) (a0 : coeff 0 a=1) (b0 : coeff 0 b=1)
    (f0 : coeff 0 f=1) (g0 : coeff 0 g=1) (e : a^3*f^2=1) (p : b^3*g^2=1) :
    Agree n f g := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind i prev =>
    intro l
    rcases i.eq_zero_or_pos with t|t
    · rw [t,f0,g0]
    rw [(radial 3 a0).mp ((cubic a0 f0).mp e) i t,
      (radial 3 b0).mp ((cubic b0 g0).mp p) i t,invStep,invStep]
    congr 1
    apply sum_congr rfl
    intro k hk
    have:=mem_range.mp hk
    simp only [part,row,h (k+1) (by omega),prev (i-(k+1)) (by omega) (by omega)]

structure Flat (n : ℕ) (u : Triple A⟦X⟧) : Prop where
  y (j : ℕ) : j ≤ n → coeff j u.y=0
  z (j : ℕ) : j ≤ n → coeff j u.z=0

lemma Flat.along {u : Triple A⟦X⟧} (s : Flat n u) (d : Table I A) (i : I) :
    Agree n (lane d u i) u.x := by
  intro j b
  rw [lane,map_add,map_add,coeff_C_mul,coeff_C_mul,s.y j b,s.z j b]
  ring1

end

end LineRadial
