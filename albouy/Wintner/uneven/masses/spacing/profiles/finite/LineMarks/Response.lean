module

public import LineGrain.Slope

@[expose] public section
namespace LineMarks
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineDigits Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

open LineDigits.Pack

def same (i j : ℕ) (q : Pack) := (volume (six j) i + -q).check

omit [CharZero K] in
lemma checkedEntry (x y z : K) {i j : ℕ} {q : Pack} (h : same i j q) :
    entry x y z i j = read x y z q := by
  have g := checked x y z h
  rw [read_plus,read_neg,←sub_eq_add_neg] at g
  exact sub_eq_zero.mp g

def atZero (d : Table I K) (i : ℕ) := (screen d i).coeff 0

def reading (p : Params K) (j : ℕ) (z : K) :=
  let q := rebase (RingHom.id K) z p
  ub q * entry p.k p.n z j 0 + ua q * entry p.k p.n z j 1 +
  ue q * entry p.k p.n z j 2 + hd q * entry p.k p.n z j 3 +
  hp q * entry p.k p.n z j 4 + hl q * entry p.k p.n z j 5

lemma reading_eq (i : I) (h : Data p d) {j : ℕ} (m : 0<j) (z : K) :
    reading p j z = gain K j * Polynomial.eval z (atZero d j) := by
  obtain ⟨s,g,u⟩ := (built d).slice i h (Polynomial.evalRingHom z)
  have a : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id K := by
    ext x
    simp
  rw [a,Polynomial.coe_evalRingHom,Polynomial.eval_X] at g
  have t:=g.volume m
  rw [←u] at t
  simpa [reading,Fin.sum_univ_succ,add_assoc,cal,atZero,screen,rebase] using t

lemma face (i : I) (h : Data p d) {j : ℕ} (m : 0<j)
    {a b c e : K} (u : ∀ z : K, reading p j z =
      gain K j * (a + b*z + c*z^2 + e*z^3)) :
    ∀ l : ℕ, ((atZero d j).coeff l) =
      (if 0=l then a else 0) + (if 1=l then b else 0) +
      (if 2=l then c else 0) + (if 3=l then e else 0) := by
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have v : atZero d j = Polynomial.C a + Polynomial.C b * Polynomial.X +
      Polynomial.C c * Polynomial.X^2 + Polynomial.C e * Polynomial.X^3 := by
    apply Polynomial.funext
    intro z
    apply mul_left_cancel₀ (gain_ne (R:=K) j)
    rw [←reading_eq i h m,u]
    simp
  intro l
  rw [v]
  simp only [Polynomial.coeff_add,Polynomial.coeff_C,Polynomial.coeff_C_mul,
    Polynomial.coeff_X,Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero,eq_comm (a:=l)]


end

end LineMarks
