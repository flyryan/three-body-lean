module

public import LineSign.Decode

@[expose] public section
namespace LineSign

namespace Form

def mass : Form → ℕ
  | .left | .right => 1
  | .atom z => z.natAbs
  | .add f g => mass f + mass g
  | .mul f g => mass f * mass g
  | .neg f => mass f
  | .pow f n => mass f ^ n

def deg : Form → ℕ
  | .left | .right => 1
  | .atom _ => 0
  | .add f g => max (deg f) (deg g)
  | .mul f g => deg f + deg g
  | .neg f => deg f
  | .pow f n => deg f * n

def Fit (n b : ℕ) (f : Form) := Cap n b (fun x y=>val x y f)

variable {w n m a b : ℕ} {f g d u v : Form}

theorem Fit.add (p : Fit n a f) (q : Fit m b g) : Fit (n+m) (max a b) (f+g) := by
  simpa only [Fit,add_val] using Cap.add p q

theorem Fit.mul (p : Fit n a f) (q : Fit m b g) : Fit (n*m) (a+b) (f*g) := by
  simpa only [Fit,mul_val] using Cap.mul p q

theorem Fit.pow (p : Fit n a f) (k : ℕ) : Fit (n^k) (a*k) (f^k) := by
  simpa only [Fit,pow_val] using Cap.pow p k

lemma Fit.pad (p : Fit (n*w^a) a f) (s : Fit w 1 d) (l : a≤b) :
    Fit (n*w^b) b (f*d^(b-a)) := by
  simpa only [Nat.one_mul,Nat.add_sub_of_le l,mul_assoc,←pow_add] using p.mul (s.pow (b-a))

lemma degree (f : Form) : (hom u v d f).degree=f.deg := by
  induction f <;> simp_all only [hom,deg,Frac.added]

theorem covered (su : Fit w 1 u) (sv : Fit w 1 v) (sd : Fit w 1 d) (f : Form) :
    Fit (f.mass * w^f.deg) f.deg (hom u v d f).top := by
  induction f with
  | left => simpa only [mass,deg,hom,pow_one,one_mul] using su
  | right => simpa only [mass,deg,hom,pow_one,one_mul] using sv
  | atom z => simpa only [mass,deg,hom,pow_zero,mul_one,Fit,atom_val] using Cap.atom z
  | add f g hi hj =>
    simp only [hom,mass,deg,Frac.added,Frac.pad,degree,add_mul]
    simpa only [max_self] using (hi.pad sd (le_max_left f.deg g.deg)).add
      (hj.pad sd (le_max_right f.deg g.deg))
  | mul f g hi hj =>
    simp only [hom,mass,deg,pow_add]
    rw [mul_mul_mul_comm]
    exact hi.mul hj
  | neg f hi =>
    simp only [hom,mass,deg,Fit,neg_val]
    exact Cap.neg hi
  | pow f k hi =>
    simp only [hom,mass,deg,pow_mul,←mul_pow]
    exact hi.pow k

end Form

end LineSign
