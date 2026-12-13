module

public import ThreeBody.SpatialCost

/-! # Reading a physical position from two approximate endpoints after many steps -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Steps

variable {v w : ℝ → Sphere} {A B : Sphere} {N j : ℕ} {b d ε δ : ℝ}

variable {l r : ℚ} {a₀ : ℕ → Sphere} {m bits : ℕ} {angles : ℕ → ℝ}

def span (d : ℝ) (l r : ℚ) := d + 12*((r:ℝ) - l)

/-- Only two approximate endpoint states are needed for this test. -/
structure Bracket (T ε d : ℝ) (l r : ℚ) (A B : Sphere) : Prop where
  order : l < r
  inside : edgeBound l r ≤ 1/2
  before : timeResidual T A + (1+|T|)*d < 0
  after : (1+|T|)*d < timeResidual T B
  small : span d l r < 1
  height : 2 * span d l r < A.2.2
  precise : 32 * span d l r < ε*A.2.2^3

lemma spread (D : DiskData v a₀) (hl : (l:ℝ) ≤ u) (hr : u ≤ (r:ℝ))
    (hi : edgeBound l r ≤ 1/2) (ha : ‖v l - A‖ ≤ d) :
    ‖v u - A‖ ≤ span d l r := by
  have hv := D.variation ((inside_edge ⟨hl,hr⟩).trans hi)
    ((edge_left _ _).trans hi) (by norm_num)
  rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hv
  apply (norm_sub_le_norm_sub_add_norm_sub _ (v l) _).trans
  unfold span
  norm_num at hv
  linarith only [hv,ha,hr]

theorem Bracket.contains (C : Bracket T ε d l r A B) (D : DiskData v a₀)
    (ha : ‖v l - A‖ ≤ d) (hb : ‖v r - B‖ ≤ d) :
    ∃ u ∈ Icc (l:ℝ) (r:ℝ), stamp (v u) = T := by
  have hi := C.inside.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hs : stamp (v l) < T := by
    rw [←residual_neg (D.positive _ ((edge_left _ _).trans_lt hi))]
    linarith only [(abs_le.mp (residual_bound T ha)).2,C.before]
  have ht : T < stamp (v r) := by
    rw [←residual_pos (D.positive _ ((edge_right _ _).trans_lt hi))]
    linarith only [(abs_le.mp (residual_bound T hb)).1,C.after]
  have ho : (l:ℝ) ≤ r := by exact_mod_cast C.order.le
  exact intermediate_value_Icc ho (D.clock_continuous hi)
    (show T ∈ Icc (stamp (v l)) (stamp (v r)) from ⟨hs.le,ht.le⟩)

theorem Bracket.position (C : Bracket T ε d l r A B) (D : DiskData v a₀)
    (M : Masses) (ha : ‖v l - A‖ ≤ d) (hb : ‖v r - B‖ ≤ d) :
    ∃ u ∈ Icc (l:ℝ) (r:ℝ), stamp (v u) = T ∧
      ‖projected M (v u) - projected M A‖ < ε := by
  obtain ⟨u,hu,h⟩ := C.contains D ha hb
  have hn := spread D hu.1 hu.2 C.inside ha
  have hp : 0 < A.2.2 := by linarith only [C.height,(norm_nonneg _).trans hn]
  have hz := D.bounded u (((inside_edge hu).trans C.inside).trans_lt (by norm_num))
  exact ⟨u,hu,h,(projected_error M hz hn C.small C.height).trans_lt
    ((div_lt_iff₀ (by positivity)).mpr C.precise)⟩

theorem Bracket.sound (C : Bracket T ε d l r A B) (H : Run M e z)
    (ha : ‖refocus M e z s l - A‖ ≤ d) (hb : ‖refocus M e z s r - B‖ ≤ d) :
    T ∈ lifetime M e z ∧ ‖orbit M e z T - projected M A‖ < ε := by
  obtain ⟨u,_,rfl,hu⟩ := C.position (H.window s) M ha hb
  rw [refocus,H.globe_positions] at hu
  refine ⟨?_,hu⟩
  rw [refocus,globe_time]
  exact mem_range_self _

end Steps

end ThreeBody.Space
