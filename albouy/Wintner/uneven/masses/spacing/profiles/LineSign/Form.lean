module

public import LineSign.Signs

@[expose] public section
namespace LineSign
open EqualStep.Pack Finset

inductive Form where
  | left
  | right
  | atom (n : ℤ)
  | add (f g : Form)
  | mul (f g : Form)
  | neg (f : Form)
  | pow (f : Form) (n : ℕ)

namespace Form
instance (n : ℕ) : OfNat Form n := ⟨.atom n⟩
instance : Add Form := ⟨.add⟩
instance : Mul Form := ⟨.mul⟩
instance : Neg Form := ⟨.neg⟩
instance : Sub Form := ⟨fun f g=>f+ -g⟩
instance : Pow Form ℕ := ⟨.pow⟩

noncomputable def val (x y : ℝ) : Form → ℝ
  | .left => x
  | .right => y
  | .atom n => n
  | .add f g => val x y f + val x y g
  | .mul f g => val x y f * val x y g
  | .neg f => -val x y f
  | .pow f n => (val x y f)^n

variable {x y : ℝ} {f g : Form} {n : ℕ}

lemma left_val : val x y left=x := by rw [val]
lemma right_val : val x y right=y := by rw [val]
lemma atom_val {z : ℤ} : val x y (.atom z)=z := by rw [val]
lemma number_val : val x y (ofNat(n))=(n:ℝ) := by
  change val x y (.atom n) = _
  rw [val];simp
lemma add_val : val x y (f+g)=val x y f+val x y g := by
  change val x y (.add f g) = _
  rw [val]
lemma neg_val : val x y (-f)= -val x y f := by
  change val x y (.neg f) = _
  rw [val]
lemma mul_val : val x y (f*g)=val x y f*val x y g := by
  change val x y (.mul f g) = _
  rw [val]
lemma sub_val : val x y (f-g)=val x y f-val x y g := by
  change val x y (f+ -g)=_
  rw [add_val,neg_val,sub_eq_add_neg]
lemma pow_val : val x y (f^n)=(val x y f)^n := by
  change val x y (.pow f n) = _
  rw [val]

def run (s : Site) (j : ℕ) : Form → Wire
  | .left => unit s 1
  | .right => unit s j
  | .atom z => constant s z
  | .add p q => total (run s j p) (run s j q)
  | .mul p q => times s (run s j p) (run s j q)
  | .neg p => EqualStep.Pack.neg (run s j p)
  | .pow p n => powW s (run s j p) n

lemma accurate (f : Form) (d j : ℕ) (e : 1<j) (x y : ℝ) :
    Sound (place d j) [x,y] (run (place d j) j f) (val x y f) := by
  induction f with
  | left =>
    apply (generator (place d j) [x,y] 1).congr
    simp [val,tag,place,Nat.mod_eq_of_lt e,Nat.div_eq_of_lt e]
  | right =>
    apply (generator (place d j) [x,y] j).congr
    simp [val,tag,place,Nat.div_self (show 0<j by omega)]
  | atom z => rw [val,run];exact EqualStep.Pack.const _ _ _
  | add _ _ a b => rw [val,run];exact a.add b
  | mul _ _ a b => rw [val,run];exact a.multiply b
  | neg _ a => rw [val,run];exact a.minus
  | pow _ n a => rw [val,run];exact a.pow n

def check (d j h : ℕ) (f : Form) :=
  accepts d h (run (place d j) j f)

def equal (d j : ℕ) (f g : Form) :=
  vanishes (place d j) (sub (run (place d j) j f) (run (place d j) j g))

theorem sign {d j h : ℕ} (hj : 1<j) (cert : check d j h f=true) (hx : 0<x) (hy : 0<y) :
    0<val x y f :=
  accepts_pos (f.accurate d j hj x y) cert hx hy

theorem same {d j : ℕ} (hj : 1<j) (cert : equal d j f g=true) (x y : ℝ) :
    val x y f=val x y g :=
  (f.accurate d j hj x y).eq (g.accurate d j hj x y) cert

end Form

end LineSign
