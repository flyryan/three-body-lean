module

public import ThreeBody.EscapeSet

/-! # The regularized isosceles reference in scalar coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

def sep (a y : ℝ) := √(y^2+a^4/4)

/-- The horizontal base length is a², the vertical height is Y and
the physical vertical speed is Q. The independent time is regularized. -/
structure Reference (a b Y Q h : ℝ → ℝ) (T : ℝ) : Prop where
  a0 : a 0 = 1
  b0 : b 0 = 0
  Y0 : Y 0 = 0
  Q0 : Q 0 = 77/20
  h0 : h 0 = -1
  pos : ∀ t ∈ Icc 0 T, 0 < sep (a t) (Y t)
  da : ∀ t ∈ Icc 0 T, HasDerivAt a (b t) t
  db : ∀ t ∈ Icc 0 T, HasDerivAt b
    (h t*a t - a t^5/(2*sep (a t) (Y t)^3)) t
  dY : ∀ t ∈ Icc 0 T, HasDerivAt Y (a t^2*Q t) t
  dQ : ∀ t ∈ Icc 0 T, HasDerivAt Q (-3*a t^2*Y t/sep (a t) (Y t)^3) t
  dh : ∀ t ∈ Icc 0 T, HasDerivAt h (-(a t)^3*b t/sep (a t) (Y t)^3) t

lemma Reference.prefix (H : Reference a b Y Q h T) (ht : t ≤ T) : Reference a b Y Q h t :=
  ⟨H.a0,H.b0,H.Y0,H.Q0,H.h0,fun _ i => H.pos _ (Icc_subset_Icc_right ht i),
    fun _ i => H.da _ (Icc_subset_Icc_right ht i),fun _ i => H.db _ (Icc_subset_Icc_right ht i),
    fun _ i => H.dY _ (Icc_subset_Icc_right ht i),fun _ i => H.dQ _ (Icc_subset_Icc_right ht i),
    fun _ i => H.dh _ (Icc_subset_Icc_right ht i)⟩

end ThreeBody.Release.Escape
