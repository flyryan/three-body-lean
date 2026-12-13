module

public import ThreeBody.SpatialChain

/-! # Comparing one fixed center with many short steps over the same interval -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

def targetArg (m : ℕ) : ℝ := ((3:ℝ)^m-1)/(3^m+1)

lemma target_inside (m : ℕ) : |targetArg m| < 1 := by
  have h : 0 < (3:ℝ)^m := by positivity
  rw [targetArg,abs_lt,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

lemma target_time (δ : ℝ) (m : ℕ) :
    expanded δ (targetArg m) = elapsed δ (fun _ => 1/2) m := by
  have hh : (1 + targetArg m) / (1-targetArg m) = (3:ℝ)^m := by
    rw [div_eq_iff (sub_pos.mpr (abs_lt.mp (target_inside m)).2).ne',targetArg]
    field_simp
    ring
  rw [expanded,hh,Real.log_pow]
  clear hh
  induction m with
  | zero => simp [elapsed]
  | succ m ih =>
    rw [elapsed,←ih,expanded,show ((1:ℝ)+1/2)/(1-1/2) = 3 by norm_num]
    push_cast
    ring

lemma length_obstruction (hq : 0 ≤ a) (ha : a < 1) (h : seriesRemainder a N < 1) :
    1 < ((N:ℝ)+1/3)*(1-a) := by
  rw [seriesRemainder,div_lt_iff₀ (sub_pos.mpr ha)] at h
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ a-1) N
  rw [show 1+(a-1) = a by ring] at hb
  linarith only [h,hb]

theorem required_length (m : ℕ) (hq : |targetArg m| ≤ a) (ha : a < 1)
    (h : seriesRemainder a N < 1) : 3^m < 2*N := by
  have hn := length_obstruction ((abs_nonneg _).trans hq) ha h
  have hi := hn.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ((le_abs_self _).trans hq) 1) (by positivity))
  have hm : 1-targetArg m = 2/((3:ℝ)^m+1) := by
    rw [targetArg]
    field_simp
    ring
  rw [hm,←mul_div_assoc,lt_div_iff₀ (by positivity)] at hi
  have h' : (3:ℝ)^m < 2*(N:ℝ) := by linarith only [hi]
  exact_mod_cast h'

variable {a₀ : ℕ → Sphere} {l r : ℚ}

/-- This lower bound is specific to the geometric remainder in Certificate.
It is a cost of this test, with no implication for arbitrary algorithms. -/
theorem single_center (D : DiskData v a₀) (m : ℕ)
    (hc : Certificate a₀ (stamp (v (targetArg m))) ε l r N) :
    3^m < 2*N := by
  obtain ⟨hl,hr⟩ := hc.bracket D (target_inside m) rfl
  have h := hc.small
  have hh : (l:ℝ) < r := by exact_mod_cast hc.order
  rw [stateRadius,stateVariation] at h
  have he : 0 ≤ 3*((r:ℝ)-l)/(1-edgeBound l r)^2 :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hh.le)) (sq_nonneg _)
  exact required_length m (inside_edge ⟨hl.le,hr.le⟩) hc.inside (by linarith only [h,he])

theorem multiple_centers (H : Run M e z) (bits m : ℕ) :
    ‖diskPath M e z (targetArg m) -
      chain M e (termsNeeded bits m) (fun _ => 1/2) (pack (z 0) 0) m‖ < (1/2:ℝ)^bits := by
  rw [diskPath,target_time]
  exact exact_budget H (by intro i _; norm_num) bits le_rfl

theorem twenty_cost (D : DiskData v a₀)
    (hc : Certificate a₀ (stamp (v (targetArg 20))) ε l r N) :
    1743392201 ≤ N ∧ 20 * termsNeeded 80 20 = 2840 := by
  have hh := single_center D 20 hc
  norm_num at hh
  exact ⟨by omega,rfl⟩

theorem direct_comparison (H : Run M e z) :
    (∀ N, seriesRemainder |targetArg 20| N < (1/2:ℝ)^80 → 1743392201 ≤ N) ∧
    20 * termsNeeded 80 20 = 2840 ∧
    ‖diskPath M e z (targetArg 20) -
      chain M e (termsNeeded 80 20) (fun _ => 1/2) (pack (z 0) 0) 20‖ < (1/2:ℝ)^80 := by
  refine ⟨?_,rfl,multiple_centers H 80 20⟩
  intro N hN
  have hh := required_length 20 le_rfl (target_inside 20) (hN.trans (by norm_num))
  norm_num at hh
  omega

end Steps

end ThreeBody.Space
