module

public import ThreeBody.SpaceNewtonPath
public import ThreeBody.SpaceSearchRead

/-! # Rational position and velocity readout, including inherited error -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

variable {U Vₚ W : Vec} {l l₁ l₂ : Lines} {R : ℕ}

open Search

def readV (f : Coeff → ℚ) (u : Vec) : Search.Point := ![f u.1,f u.2.1,f u.2.2]

def readL (f : Coeff → ℚ) (l : Lines) : Positions :=
  (readV f l.1,readV f l.2.1,readV f l.2.2)

def initial (R : ℕ) (r : ℚ) (l : Lines) :=
  readL (fun p => r⁻¹ * ((R:ℚ)⁻¹ * (p.headD 0:ℤ))) l

def terminal (R : ℕ) (r : ℚ) (l : Lines) :=
  readL (fun p => r⁻¹ * ((R:ℚ)⁻¹ * (p.sum:ℤ))) l

lemma readV_ok {f : Coeff → ℚ} (hf : ∀ p, (f p:ℝ) = y * (z * ev p x)) (u : Vec) :
    point (readV f u) = y • z • vec u x := by
  ext i
  fin_cases i <;> simp [point,readV,vec,raw,hf]

lemma readL_ok {f : Coeff → ℚ} (hf : ∀ p, (f p:ℝ) = y * (z * ev p x)) (l : Lines) :
    realize (readL f l) = y • z • lines l x := by
  simp only [readL,realize,readV_ok hf,lines]
  rfl

lemma initial_ok (R : ℕ) (r : ℚ) (l : Lines) :
    realize (initial R r l) = (r:ℝ)⁻¹ • curve R l 0 := by
  apply readL_ok
  intro p
  simp [ev_first]

lemma terminal_ok (R : ℕ) (r : ℚ) (l : Lines) :
    realize (terminal R r l) = (r:ℝ)⁻¹ • curve R l 1 := by
  apply readL_ok
  intro p
  simp only [ev_last,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,Rat.cast_intCast]

def deltaV (x y : Search.Point) : ℚ :=
  |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2|

def delta (x y : Positions) : ℚ :=
  max (deltaV x.1 y.1) (max (deltaV x.2.1 y.2.1) (deltaV x.2.2 y.2.2))

lemma deltaV_ok (x y : Search.Point) : ‖point x-point y‖ ≤ (deltaV x y:ℝ) := by
  apply (norm_le_abs _).trans
  simp only [deltaV,Rat.cast_add,Rat.cast_abs,Rat.cast_sub]
  exact le_rfl

lemma delta_ok (x y : Positions) : ‖realize x-realize y‖ ≤ (delta x y:ℝ) := by
  simp only [delta,Rat.cast_max,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,realize]
  exact max_le_max (deltaV_ok _ _) (max_le_max (deltaV_ok _ _) (deltaV_ok _ _))

structure Box where
  time : ℚ
  q : Positions
  v : Positions
  eq : ℚ
  ev : ℚ

def Holds (b : Box) (F : ℝ → Triple3) : Prop :=
  ‖F b.time - realize b.q‖ ≤ (b.eq:ℝ) ∧ ‖deriv F b.time - realize b.v‖ ≤ (b.ev:ℝ)

variable {B₀ : Box}

lemma Holds.position (hb : Holds B₀ F) (R : ℕ) (l : Lines) :
    ‖F B₀.time - curve R l 0‖ ≤ ((B₀.eq + delta B₀.q (initial R 1 l) : ℚ):ℝ) := by
  have ha := delta_ok B₀.q (initial R 1 l)
  rw [initial_ok,Rat.cast_one,inv_one,one_smul] at ha
  rw [Rat.cast_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb.1 ha)

lemma Holds.velocity (hb : Holds B₀ F) (R : ℕ) {r : ℚ} (hr : r ≠ 0) (l : Lines) :
    ‖(r:ℝ) • deriv F B₀.time - curve R l 0‖ ≤
      ((|r| * (B₀.ev + delta B₀.v (initial R r l)) : ℚ):ℝ) := by
  have ht : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  have ha := delta_ok B₀.v (initial R r l)
  rw [initial_ok] at ha
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb.2 ha)
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_abs,←Real.norm_eq_abs]
  have he := mul_le_mul_of_nonneg_left hh (norm_nonneg (r:ℝ))
  rwa [←norm_smul,smul_sub,smul_inv_smul₀ ht] at he

end Newton

end ThreeBody.Space
