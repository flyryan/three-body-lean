module

public import ThreeBody.SpaceLocalTube

/-! # Executable integer polynomials and their real values -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

abbrev Coeff := List ℤ

noncomputable def ev : Coeff → ℝ → ℝ
  | [],_ => 0
  | a::p,x => a + x * ev p x

def cost : Coeff → ℕ
  | [] => 0
  | a::p => a.natAbs + cost p

def plus : Coeff → Coeff → Coeff
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::plus p q

def opposite (p : Coeff) := p.map Int.neg
def minus (p q : Coeff) := plus p (opposite q)
def times (a : ℤ) (p : Coeff) := p.map (a*·)

def convolution : Coeff → Coeff → Coeff
  | [],_ => []
  | a::p,q => plus (times a q) (0::convolution p q)

def derivative : Coeff → Coeff
  | [] => []
  | _::p => plus p (0::derivative p)

lemma cast_abs (a : ℤ) : (a.natAbs : ℝ) = |(a:ℝ)| := by
  rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem ev_bound (p : Coeff) (hx : x ∈ Icc (0:ℝ) 1) : |ev p x| ≤ cost p := by
  induction p with
  | nil => simp [ev,cost]
  | cons a p ih =>
    simp only [ev,cost,Nat.cast_add,cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans ih

lemma plus_ev (p q : Coeff) (x : ℝ) : ev (plus p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,ev]
    | cons b q => simp only [plus,ev,ih,Int.cast_add]; ring

lemma opposite_ev (p : Coeff) (x : ℝ) : ev (opposite p) x = -ev p x := by
  induction p with
  | nil => simp [opposite,ev]
  | cons a p ih =>
    change ev ((-a)::opposite p) x = _
    rw [ev,ev,ih,Int.cast_neg]
    ring

lemma minus_ev (p q : Coeff) (x : ℝ) : ev (minus p q) x = ev p x - ev q x := by
  rw [minus,plus_ev,opposite_ev,sub_eq_add_neg]

lemma times_ev (a : ℤ) (p : Coeff) (x : ℝ) : ev (times a p) x = a * ev p x := by
  induction p with
  | nil => simp [times,ev]
  | cons b p ih =>
    change ev ((a*b)::times a p) x = _
    rw [ev,ev,ih,Int.cast_mul]
    ring

theorem convolution_ev (p q : Coeff) (x : ℝ) :
    ev (convolution p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [convolution,ev]
  | cons a p ih =>
    rw [convolution,plus_ev,times_ev,ev,ev,ih,Int.cast_zero]
    ring

theorem ev_deriv (p : Coeff) (x : ℝ) :
    HasDerivAt (ev p) (ev (derivative p) x) x := by
  induction p with
  | nil =>
    change HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 x
    exact hasDerivAt_const _ _
  | cons a p ih =>
    rw [derivative,plus_ev,ev,Int.cast_zero,zero_add]
    have h := (((hasDerivAt_id' x).mul ih).const_add (a:ℝ))
    rw [one_mul] at h
    exact h

lemma ev_first (p : Coeff) : ev p 0 = (p.headD 0:ℝ) := by
  cases p <;> simp [ev]

lemma ev_last (p : Coeff) : ev p 1 = (p.sum:ℝ) := by
  induction p with
  | nil => simp [ev]
  | cons a p ih => simp [ev,ih]

end Local

end ThreeBody.Space
