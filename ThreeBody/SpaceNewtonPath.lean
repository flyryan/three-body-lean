module

public import ThreeBody.SpaceNewtonVector

/-! # Position jets, integer norm bounds and lower separation tests -/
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

def innerZ (u v : Vec) : Coeff :=
  plus (plus (mulZ u.1 v.1) (mulZ u.2.1 v.2.1)) (mulZ u.2.2 v.2.2)

lemma innerZ_eq (u v : Vec) (x : ℝ) :
    ev (innerZ u v) x = ⟪vec u x,vec v x⟫ := by
  simp only [innerZ,plus_ev,mulZ_ev,PiLp.inner_apply,Fin.sum_univ_three,
    vec_0,vec_1,vec_2,Real.inner_apply]

lemma size_eq (u : Vec) (x : ℝ) : ev (innerZ u u) x = ‖vec u x‖^2 := by
  rw [innerZ_eq,real_inner_self_eq_norm_sq]

def mass (v : Vec) := cost v.1 + cost v.2.1 + cost v.2.2

lemma norm_le_abs (u : E) : ‖u‖ ≤ |u 0| + |u 1| + |u 2| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm3]
  have h (a b : ℝ) : 0 ≤ |a| * |b| := by positivity
  nlinarith only [sq_abs (u 0),sq_abs (u 1),sq_abs (u 2),
    h (u 0) (u 1),h (u 0) (u 2),h (u 1) (u 2)]

lemma vec_bound (u : Vec) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖vec u x‖ ≤ mass u := by
  apply (norm_le_abs _).trans
  rw [mass,Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add (ev_bound _ hx) (ev_bound _ hx)) (ev_bound _ hx)

def radius (l : Lines) : ℕ := max (mass l.1) (max (mass l.2.1) (mass l.2.2))

noncomputable def lines (l : Lines) (x : ℝ) : Triple3 :=
  (vec l.1 x,vec l.2.1 x,vec l.2.2 x)

noncomputable def curve (R : ℕ) (l : Lines) (x : ℝ) : Triple3 := (R:ℝ)⁻¹ • lines l x

lemma lines_bound (l : Lines) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖lines l x‖ ≤ radius l := by
  simp only [lines,Prod.norm_def,radius,Nat.cast_max]
  exact max_le_max (vec_bound _ hx) (max_le_max (vec_bound _ hx) (vec_bound _ hx))

def differentiate (l : Lines) : Lines := (diffV l.1,diffV l.2.1,diffV l.2.2)

lemma lines_deriv (l : Lines) (x : ℝ) :
    HasDerivAt (lines l) (lines (differentiate l) x) x :=
  (vec_deriv _ x).prodMk ((vec_deriv _ x).prodMk (vec_deriv _ x))

lemma curve_deriv (R : ℕ) (l : Lines) (x : ℝ) :
    HasDerivAt (curve R l) (curve R (differentiate l) x) x :=
  (lines_deriv l x).const_smul ((R:ℝ)⁻¹)

def directed (l : Lines) : Lines :=
  (subV l.2.1 l.1,subV l.2.2 l.2.1,subV l.2.2 l.1)

lemma directed_eq (R : ℕ) (l : Lines) (x : ℝ) :
    curve R (directed l) x = gaps (curve R l x) := by
  simp only [directed,curve,lines,subV_eq,gaps,Prod.smul_fst,Prod.smul_snd,← smul_sub]
  rfl

def low (p : Coeff) : ℤ := p.headD 0 - cost p.tail

lemma low_ok (p : Coeff) (hx : x ∈ Icc (0:ℝ) 1) : (low p : ℝ) ≤ ev p x := by
  cases p with
  | nil => simp [low,cost,ev]
  | cons a p =>
    simp only [low,List.headD_cons,List.tail_cons,Int.cast_sub,Int.cast_natCast,ev]
    have h : |x*ev p x| ≤ cost p := by
      rw [abs_mul,abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (ev_bound p hx)
    linarith only [(abs_le.mp h).1]

end Newton

end ThreeBody.Space
