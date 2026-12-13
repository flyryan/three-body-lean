module

public import ThreeBody.SpaceForces

/-! # Two explicit sections cover the spatial Hopf map -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma section_identity {a b c d r : ℝ} (hd : 0 < d)
    (hs : d^2 = (r+c)/2) (hr : r^2 = a^2 + b^2 + c^2) :
    d^2 - (a/(2*d))^2 - (b/(2*d))^2 = c := by
  have h : 4*d^2 * (d^2 - (a/(2*d))^2 - (b/(2*d))^2 - c) = 0 := by
    rw [div_pow,div_pow,mul_pow]
    calc
      _ = 4*(d^2)^2 - a^2 - b^2 - 4*d^2*c := by field_simp; ring
      _ = 0 := by rw [hs]; linear_combination hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

lemma section_north {x : E} {d : ℝ} (hd : 0 < d) (hs : d^2 = (‖x‖ + x 2)/2) :
    Q !₂[d,0,x 0/(2*d),-(x 1/(2*d))] = x := by
  have h := section_identity hd hs (norm3 x)
  ext i
  fin_cases i <;> simp [Q,L]
  · field_simp
    ring
  · field_simp
    ring
  · linear_combination h

lemma section_south {x : E} {d : ℝ} (hd : 0 < d) (hs : d^2 = (‖x‖ + -x 2)/2) :
    Q !₂[x 0/(2*d),x 1/(2*d),d,0] = x := by
  have h := section_identity (a := x 0) (b := x 1) hd hs (by rw [neg_sq,norm3])
  ext i
  fin_cases i <;> simp [Q,L]
  · field_simp
    ring
  · field_simp
    ring
  · linear_combination -h

theorem Q_surjective : Function.Surjective Q := by
  intro x
  by_cases h : x = 0
  · refine ⟨0,?_⟩
    exact norm_eq_zero.mp (by simp [Q_norm]) |>.trans h.symm
  have hx := norm_pos_iff.mpr h
  rcases le_total 0 (x 2) with hb|hb
  · have hp : 0 < (‖x‖+x 2)/2 := by positivity
    exact ⟨_,section_north (Real.sqrt_pos.mpr hp) (Real.sq_sqrt hp.le)⟩
  have hp : 0 < (‖x‖ + -x 2)/2 := by linarith
  exact ⟨_,section_south (Real.sqrt_pos.mpr hp) (Real.sq_sqrt hp.le)⟩

def canon (u : U) (x : E) := (2:ℝ) • Lt u x

lemma canon_B (u : U) (x : E) : B u (canon u x) = ‖u‖^2 • x := by
  rw [B,canon,L_smul_right,LLt]
  module

lemma canon_P {u : U} (hu : 0 < ‖u‖^2) (x : E) : P u (canon u x) = x := by
  rw [P,canon_B,inv_smul_smul₀ hu.ne']

lemma canon_horizontal (u : U) (x : E) : ⟪J u,canon u x⟫ = 0 := by
  rw [canon,real_inner_smul_right,Lt_J,mul_zero]

end ThreeBody.Space
