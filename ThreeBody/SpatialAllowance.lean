module

public import ThreeBody.SpatialPlan

/-! # Explicit integer choices of precision and mesh size for a given physical tolerance -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

def above (x : ℝ) : ℕ := ⌊x⌋₊+1

lemma below_above (x : ℝ) : x < (above x:ℝ) := by
  rw [above,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one x

def accuracy (x : ℝ) := above (-Real.log x / Real.log 2)

lemma accuracy_ok (hx : 0 < h) : (1/2:ℝ)^accuracy h < h := by
  have hl := (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
    (below_above (-Real.log h / Real.log 2))
  rw [← Real.log_lt_log_iff (by positivity) hx,Real.log_pow,
    Real.log_div one_ne_zero (by norm_num),Real.log_one]
  unfold accuracy
  linarith only [hl]

def subdivisions (b ε : ℝ) := above (64 / requiredRadius b ε)

def errorLimit (M : Masses) (e T b h : ℝ) :=
  min h (b/2 * clockGap M e b h / (2 * (1+|T|)))

lemma errorLimit_pos (M : Masses) (e T : ℝ) (hb : 0 < b) (hh : 0 < h) :
    0 < errorLimit M e T b h := by
  have hg := gap_pos M e hb hh
  unfold errorLimit
  positivity

lemma sufficient (M : Masses) (e T : ℝ) (hb : 0 < b) (hε : 0 < ε)
    {n : ℕ} (hn : 0 < n) (hn' : 64 / requiredRadius b ε < n) (hd : 0 ≤ d)
    (hd' : d < errorLimit M e T b (spacing n)) :
    Margins M e T ε b (spacing n) d := by
  have hh := spacing_pos hn
  have hm := (div_lt_iff₀ (requiredRadius_pos hb hε)).mp hn'
  have hs : 64 * spacing n < requiredRadius b ε := by
    rw [spacing,←div_eq_mul_inv,div_lt_iff₀' (by positivity)]
    exact hm
  have hr : requiredRadius b ε ≤ 1 := min_le_left _ _
  refine ⟨hb,hε,hh,hd,by linarith only [hs,hr],?_,?_⟩
  · linarith only [hs,hh,hd'.trans_le (min_le_left _ _)]
  exact (lt_div_iff₀' (by positivity)).mp (hd'.trans_le (min_le_right _ _))

def budget (M : Masses) (e T ε b L : ℝ) : Plan :=
  let n := subdivisions b ε
  ⟨above (aim (width M e) L), n, accuracy (errorLimit M e T b (spacing n))⟩

theorem budget_fits (M : Masses) (e T L : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    Fits (budget M e T ε b L) M e T ε b L := by
  have hn : 0 < subdivisions b ε := Nat.succ_pos _
  exact ⟨(below_above _).le,hn,sufficient M e T hb hε hn (below_above _)
    (by positivity) (accuracy_ok (errorLimit_pos M e T hb (spacing_pos hn)))⟩

end Horizon

end ThreeBody.Space
