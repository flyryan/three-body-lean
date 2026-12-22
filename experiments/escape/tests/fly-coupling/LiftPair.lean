import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two determinations at a radial pole, in scaled units.
Only the real arithmetic of the obstruction is asserted here. -/
namespace Three.LiftPair
noncomputable section

/-- Residue after the common factor, before clearing. -/
def raw (b m h r : ℝ) : ℝ :=
  b^2*h^2/(2*r^3) - (m^2-b^2*h^2)/(r^3*(r+h)^2)

/-- Multiply each reading by its own signed factor. -/
def test (b m h r : ℝ) : ℝ := b^2*h^2*(r+h)^2 - 2*(m^2-b^2*h^2)

def centre (b h : ℝ) : ℝ := b^2*h^2*(3/2+h^2)

variable {a b m h d r : ℝ}

theorem clear (hr : r ≠ 0) (hs : r+h ≠ 0) :
    2*r^3*(r+h)^2*raw b m h r = test b m h r := by
  unfold raw test
  field_simp

theorem weighted (hd : d ≠ 0) (hp : d+h ≠ 0) (hn : -d+h ≠ 0) :
    (d+h)^2*raw b m h d + (-d+h)^2*raw b m h (-d) =
      2*b^2*h^3/d^2 := by
  unfold raw
  field_simp
  ring

theorem separates (hb : 0 < b) (hh : 0 < h) (hd : 0 < d) (rel : d^2=1+h^2)
    {E F : ℝ} (p : (E^2-F^2)*raw b m h d=0)
    (q : (E^2-F^2)*raw b m h (-d)=0) : E=F ∨ E= -F := by
  have less : h < d := by nlinarith
  have k := weighted (b:=b) (m:=m) (h:=h) hd.ne' (by positivity) (by linarith)
  have z : (E^2-F^2)*(2*b^2*h^3/d^2) = 0 := by
    rw [← k, mul_add, mul_left_comm _ ((d+h)^2), mul_left_comm _ ((-d+h)^2), p, q]
    ring
  have diff := (mul_eq_zero.mp z).resolve_right (by positivity)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp diff)

private theorem max_abs_pair (x y : ℝ) (hy : 0 ≤ y) :
    max |x+y| |x-y| = |x|+y := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (add_nonneg h hy)]
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr (h.trans hy))]
    rw [max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring

theorem strength (hh : 0 ≤ h) (hd : 0 ≤ d) (rel : d^2=1+h^2) :
    max |test b m h d| |test b m h (-d)| =
      2*|centre b h-m^2| + 2*b^2*h^3*d := by
  have xp : test b m h d = 2*(centre b h-m^2)+2*b^2*h^3*d := by
    unfold test centre
    calc
      _ = b^2*h^2*(d^2 + 2*d*h + h^2) - 2*(m^2-b^2*h^2) := by ring
      _ = _ := by rw [rel]; ring
  have xn : test b m h (-d) = 2*(centre b h-m^2)-2*b^2*h^3*d := by
    unfold test centre
    calc
      _ = b^2*h^2*(d^2 - 2*d*h + h^2) - 2*(m^2-b^2*h^2) := by ring
      _ = _ := by rw [rel]; ring
  rw [xp, xn, max_abs_pair _ _ (by positivity),abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]

theorem best_iff (hb : 0 < b) (hh : 0 < h) (hd : 0 < d) (rel : d^2=1+h^2) :
    (∃ a : ℝ, 0<a ∧ max |test b (2*a+b) h d| |test b (2*a+b) h (-d)| =
      2*b^2*h^3*d) ↔ 1/2 < h^2 := by
  have gap : centre b h - b^2 = b^2*(h^2-1/2)*(h^2+2) := by unfold centre; ring
  constructor
  · rintro ⟨a,ha,he⟩
    rw [strength hh.le hd.le rel, add_eq_right, mul_eq_zero] at he
    have same := sub_eq_zero.mp (abs_eq_zero.mp (he.resolve_left two_ne_zero))
    by_contra! hn
    have bad : centre b h - b^2 ≤ 0 := by
      rw [gap]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hn)) (by positivity)
    rw [same] at bad
    nlinarith [mul_pos ha hb]
  · intro hn
    have high : b^2 < centre b h := sub_pos.mp (by
      rw [gap]
      have : 0 < h^2-1/2 := sub_pos.mpr hn
      positivity)
    have nz := (sq_nonneg b).trans high.le
    have right := Real.sq_sqrt nz
    have bigger : b < Real.sqrt (centre b h) := by
      nlinarith [Real.sqrt_nonneg (centre b h)]
    refine ⟨(Real.sqrt (centre b h)-b)/2, by linarith, ?_⟩
    rw [show 2*((Real.sqrt (centre b h)-b)/2)+b = Real.sqrt (centre b h) by ring,
      strength hh.le hd.le rel, right, sub_self, abs_zero, mul_zero, zero_add]

theorem one_lift :
    (0 < (37:ℝ) ∧ (17/8:ℝ)^2=1+(15/8:ℝ)^2 ∧ (17/8:ℝ)^2≠4 ∧
      raw 16 (2*37+16) (15/8) (17/8) = 0 ∧ raw 16 (2*37+16) (15/8) (-(17/8)) ≠ 0) ∧
    (let k : ℝ := 24/71
     let d := (1/k+k)/2
     let h := (1/k-k)/2
     let a := (h*(73/71)-1)/2
     0<a ∧ 0<h ∧ 0<d ∧ d^2=1+h^2 ∧ d^2≠4 ∧
       raw 1 (2*a+1) h d ≠ 0 ∧ raw 1 (2*a+1) h (-d) = 0) := by
  norm_num [raw]

end
end Three.LiftPair

#print axioms Three.LiftPair.clear
#print axioms Three.LiftPair.weighted
#print axioms Three.LiftPair.separates
#print axioms Three.LiftPair.strength
#print axioms Three.LiftPair.best_iff
#print axioms Three.LiftPair.one_lift
