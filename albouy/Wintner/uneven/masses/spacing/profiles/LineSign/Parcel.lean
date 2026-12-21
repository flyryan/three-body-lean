module

public import LineSign.Form

@[expose] public section
namespace LineSign

namespace Form

/-- Numerator over the named common denominator to a specified power. -/
structure Frac where
  top : Form
  degree : ℕ

def Frac.pad (d : Form) (a : Frac) (n : ℕ) : Form :=
  a.top * d^(n-a.degree)

def Frac.added (d : Form) (a b : Frac) : Frac :=
  let n:=max a.degree b.degree
  ⟨a.pad d n + b.pad d n,n⟩

def hom (u v d : Form) : Form → Frac
  | .left => ⟨u,1⟩
  | .right => ⟨v,1⟩
  | .atom z => ⟨.atom z,0⟩
  | .add f g => Frac.added d (hom u v d f) (hom u v d g)
  | .mul f g =>
    let a:=hom u v d f
    let b:=hom u v d g
    ⟨a.top*b.top,a.degree+b.degree⟩
  | .neg f =>
    let a:=hom u v d f
    ⟨-a.top,a.degree⟩
  | .pow f n =>
    let a:=hom u v d f
    ⟨a.top^n,a.degree*n⟩

variable {x y c : ℝ} {u v d f : Form}

def Frac.Valid (x y : ℝ) (d : Form) (a : Frac) (c : ℝ) :=
  val x y a.top = c*(val x y d)^a.degree

lemma Frac.Valid.pad {a : Frac} {n : ℕ}
    (h : Valid x y d a c) (le : a.degree ≤ n) :
    val x y (a.pad d n) = c*(val x y d)^n := by
  rw [Frac.pad,mul_val,pow_val,h, mul_assoc,←pow_add,Nat.add_sub_of_le le]

lemma hom_valid (h : val x y d ≠ 0) (f : Form) :
    Frac.Valid x y d (hom u v d f)
      (val (val x y u/val x y d) (val x y v/val x y d) f) := by
  induction f with
  | left | right =>
    simp only [Frac.Valid,hom,left_val,right_val,pow_one,div_mul_cancel₀ _ h]
  | atom z =>
    simp only [Frac.Valid,hom,atom_val,pow_zero,mul_one]
  | add f g ih ik =>
    simp only [Frac.Valid,hom,Frac.added,val,add_val]
    rw [ih.pad (le_max_left _ _),ik.pad (le_max_right _ _),add_mul]
  | mul f g ih ik =>
    simp only [Frac.Valid,hom,val,mul_val]
    rw [ih,ik,pow_add,mul_mul_mul_comm]
  | neg f ih =>
    simp only [Frac.Valid,hom,val,neg_val]
    rw [ih,neg_mul]
  | pow f n ih =>
    simp only [Frac.Valid,hom,val,pow_val]
    rw [ih,mul_pow,pow_mul]

theorem certify {bits width height : ℕ} (h : 1<width)
    (hc : check bits width height (hom u v d f).top=true)
    (hx : 0<x) (hy : 0<y) (hd : 0<val x y d) :
    0<val (val x y u/val x y d) (val x y v/val x y d) f := by
  have hs:=sign h hc hx hy
  rw [hom_valid (u:=u) (v:=v) hd.ne' f] at hs
  exact pos_of_mul_pos_left hs (by positivity)

end Form

end LineSign
