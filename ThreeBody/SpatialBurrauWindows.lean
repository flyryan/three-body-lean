module

public import ThreeBody.SpatialBurrauSweep

/-! # Approach to the final ellipse in both directions on every sufficiently late window -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

/-- Both sides of the distance comparison on a whole time interval.
The target curve is fixed. Each point on either set has a match in the other. -/
def Covers (f : ℝ → Triple3) (A B : E) (s r : ℝ) : Prop :=
  (∀ t ∈ Icc s (s+151), ∃ L ∈ locus A B, ‖L-pair (f t)‖ ≤ r) ∧
  (∀ L ∈ locus A B, ∃ t ∈ Icc s (s+151), ‖L-pair (f t)‖ ≤ r)

lemma Covers.enlarge (h : Covers f A B s r) (he : r ≤ a) : Covers f A B s a :=
  ⟨fun t ht => let ⟨L,hl,hw⟩ := h.1 t ht; ⟨L,hl,hw.trans he⟩,
   fun L hl => let ⟨t,ht,hw⟩ := h.2 L hl; ⟨t,ht,hw.trans he⟩⟩

structure Follows (f : ℝ → Triple3) (T : ℝ) (A B : E) : Prop where
  orbit : Elliptic A B
  angular : Approaches (hVec f) T A
  shape : Approaches (eVec f) T B
  windows : ∀ s ≥ T, Covers f A B s (194400/(28+(s-T))^2)

/-- A finite entrance condition forces the late motion to fill out
a single ellipse, with one error estimate for both directions. -/
theorem Launch.follows (h : Launch f D T) (H : MaximalFlight masses Q V D f) :
    ∃ A B, Follows f T A B := by
  obtain ⟨A,B,ha,hb⟩ := h.elements H
  have he := h.elliptic H ha hb
  refine ⟨A,B,he,ha,hb,fun s hs => ⟨?_,?_⟩⟩
  · intro t ht
    exact ⟨_,(h.pointwise H ha hb (hs.trans ht.1)).1,h.uniform H ha hb hs ht.1⟩
  intro L hl
  obtain ⟨t,ht,hd,hp⟩ := h.sweep H hs (he.horiz_pos hl)
  have hw := h.uniform H ha hb hs ht.1
  rw [he.hit hl hd hp] at hw
  exact ⟨t,ht,hw⟩

theorem Follows.converges (h : Follows f T A B) (he : 0 < e) :
    ∀ᶠ s in atTop, Covers f A B s e := by
  have hw : Tendsto (fun s => 194400/(28+(s-T))^2) atTop (𝓝 (0:ℝ)) :=
    ((horizon_clock T).atTop_pow₀ (by decide : (2:ℕ) ≠ 0)).const_div_atTop _
  filter_upwards [eventually_ge_atTop T,hw.eventually (gt_mem_nhds he)] with s hs hw'
  exact (h.windows s hs).enlarge hw'.le

end Burrau

end ThreeBody.Space
