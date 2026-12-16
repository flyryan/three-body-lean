module

public import ThreeBody.SpatialParityGood

/-! # A common record with distinct rivals at every single order -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Parity
open Weighed
open Many (Units Realizes empty)
variable {X Y : Trial t} {j : Data} {m : ℕ} {K T₀ ε ρ z' y₀ : ℝ} {u₀ : Units M}

variable {y' : ℝ}

/-- The first two series are even and distinct. The last two are
reflections of each other and have a nonzero odd term. -/
structure Pattern (J K L H : Coeff) : Prop where
  pair : empty.reads J K
  cross : empty.reads J L
  flat : ∀ n, n%2=1 → J n=0 ∧ K n=0
  reverse : ∀ n, H n=(-1)^n*L n
  angle : J 12≠K 12
  twist : L 13≠H 13

lemma zero_odd (hi : Possible i) (he : i=turn i) (hn : n%2=1) : record i n=0 := by
  have hh := backward hi n
  rw [←he,(Nat.odd_iff.mpr hn).neg_one_pow] at hh
  linarith only [hh]

lemma Ready.pattern (h : Ready u₀ ε z z' T y') (hm : M.m₂≠M.m₃) :
    Pattern (record (row₁ u₀ ε z T)) (record (row₂ u₀ ε z T))
      (record (row₃ u₀ ε z' T y')) (record (turn (row₃ u₀ ε z' T y'))) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.good
  obtain ⟨ha,hb,_⟩ := h.diff hm
  refine ⟨?_,?_,?_,backward h₃.possible,?_,?_⟩
  · intro n hn
    have he := (empty.higher hn).trans (show 16≤20 by decide)
    rw [h₁.possible.low he,h₂.possible.low he]
    exact h.symmetric n hn
  · intro n hn
    have he := (empty.higher hn).trans (show 16≤20 by decide)
    rw [h₁.possible.low he,h₃.possible.low he]
    exact h.crossing n hn
  · intro n hn
    exact ⟨zero_odd h₁.possible (by simp [row₁,turn,point,Units.row]) hn,
      zero_odd h₂.possible (by simp [row₂,turn,point,Units.row]) hn⟩
  · rw [h₁.possible.low (by decide),h₂.possible.low (by decide)]
    exact ha
  rw [h₃.possible.low (by decide),h₃.turn_good.possible.low (by decide)]
  exact hb

namespace Pattern
variable {J K L H : Coeff}

lemma other (h : Pattern J K L H) : empty.reads J H := by
  intro n hn
  rw [h.cross n hn,h.reverse]
  simp [empty,Prior.rows] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num
  have hh := (h.cross 3 (by simp [empty,Prior.rows])).symm.trans (h.flat 3 (by decide)).1
  simp [hh]

lemma at_order (h : Pattern J K L H) (n : ℕ) : J n=K n ∨ L n=H n := by
  rcases Nat.even_or_odd n with he|ho
  · right
    rw [h.reverse,he.neg_one_pow,one_mul]
  have hh := h.flat n (Nat.odd_iff.mp ho)
  exact .inl (hh.1.trans hh.2.symm)

lemma change (h : Pattern J K L H) (hl : 0<ℓ) : Pattern (Similarity.change ℓ J)
    (Similarity.change ℓ K) (Similarity.change ℓ L) (Similarity.change ℓ H) := by
  refine ⟨fun n hn => congrArg _ (h.pair n hn),fun n hn => congrArg _ (h.cross n hn),
    ?_,?_,?_,?_⟩
  · intro n hn
    simp only [Similarity.change,(h.flat n hn).1,(h.flat n hn).2,mul_zero,and_self]
  · intro n
    simp only [Similarity.change,h.reverse]
    ring
  · exact mt (mul_left_cancel₀ (Similarity.positive hl _).ne') h.angle
  exact mt (mul_left_cancel₀ (Similarity.positive hl _).ne') h.twist

end Pattern

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
