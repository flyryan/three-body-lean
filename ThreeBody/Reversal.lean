module

public import ThreeBody.SideGrowth

/-! # A transverse crossing for an open set of scalene triangles

The sign of b distinguishes a longest base from a shortest base.
The sign of s specifies the order of the other sides after crossing.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E} {b s T U : ℝ} {q v : ℝ → Bodies E}

def Extreme (b : ℝ) (Q : Bodies E) :=
  0 < b*(d23 Q-d12 Q) ∧ 0 < b*(d23 Q-d13 Q)

def Reverses (M : Masses) (b s T : ℝ) (X : Bodies E) : Prop :=
  ∃ q v : ℝ → Bodies E, q 0 = X ∧ Drop M T q v ∧
    (∀ t ∈ Icc 0 T, Extreme b (q t)) ∧
    s*gap (q 0) < 0 ∧ 0 < s*gap (q T) ∧
    (∀ t ∈ Ioc 0 T, 0 < s*rate (q t) (v t)) ∧
    ∃! t : ℝ, t ∈ Ioo 0 T ∧ gap (q t) = 0

lemma Drop.restrict (H : Drop M U q v) (ht : 0 < T) (hu : T ≤ U) :
    Drop M T q v :=
  ⟨ht,H.rest,fun t h => H.rank t ⟨h.1,h.2.trans hu⟩,
    fun t h => H.speed t ⟨h.1,h.2.trans hu⟩,fun t h => H.newton t ⟨h.1,h.2.trans hu⟩⟩

omit [InnerProductSpace ℝ E] in
lemma Extreme.near (he : Extreme b Q) : ∀ᶠ X in 𝓝 Q, Extreme b X := by
  have h₁ : Continuous (fun X : Bodies E => b*(d23 X-d12 X)) := by
    unfold d23 d12;fun_prop
  have h₂ : Continuous (fun X : Bodies E => b*(d23 X-d13 X)) := by
    unfold d23 d13;fun_prop
  exact ((h₁.tendsto Q).eventually (lt_mem_nhds he.1)).and
    ((h₂.tendsto Q).eventually (lt_mem_nhds he.2))

/-- The deadline can be arbitrarily short. After it is fixed, a common
observation time works for every sufficiently nearby triangle on the
specified side of equality. -/
theorem crossing_near [CompleteSpace E] (hq : triangle Q) (he : gap Q = 0)
    (hb : Extreme b Q) (ha : 0 < s*curvature M Q 0) {τ : ℝ} (hτ : 0 < τ) :
    ∃ T ∈ Ioo 0 τ, ∀ᶠ X in 𝓝 Q, s*gap X < 0 → Reverses M b s T X := by
  let c := s*curvature M Q 0 / 2
  have hc : 0 < c := half_pos ha
  have h₁ : ∀ᶠ z in 𝓝 (Q,(0:Bodies E)), Extreme b z.1 :=
    (continuous_fst.tendsto _).eventually hb.near
  have h₂ : ∀ᶠ z in 𝓝 (Q,(0:Bodies E)), c < s*curvature M z.1 z.2 :=
    (tendsto_const_nhds.mul (curvature_cont M hq 0)).eventually (lt_mem_nhds (half_lt_self ha))
  obtain ⟨U,hU,h⟩ := from_rest M hq (h₁.and h₂)
  let T := min U (τ/2)
  have hT : 0 < T := lt_min hU (half_pos hτ)
  have hu : T ≤ U := min_le_left _ _
  have hsmall : -(c*T^2/2) < s*gap Q := by
    rw [he,mul_zero]
    exact neg_lt_zero.mpr (by positivity)
  have hw : ∀ᶠ X in 𝓝 Q, -(c*T^2/2) < s*gap X :=
    ((continuous_const.mul gap_cont).tendsto Q).eventually (lt_mem_nhds hsmall)
  refine ⟨T,⟨hT,(min_le_right _ _).trans_lt (half_lt_self hτ)⟩,?_⟩
  filter_upwards [h,hw] with X hX hw'
  rintro hi
  obtain ⟨q,v,h₀,G,hr⟩ := hX
  have H := G.restrict hT hu
  have hj (t : ℝ) (ht : t ∈ Icc 0 T) : c ≤ s*curvature M (q t) (v t) :=
    (hr t ⟨ht.1,ht.2.trans hu⟩).2.le
  rw [← h₀] at hi hw'
  have hz : 0 < s*gap (q T) :=
    lt_of_lt_of_le (by linarith only [hw']) (H.gap_bound hj (right_mem_Icc.mpr hT.le))
  exact ⟨q,v,h₀,H,fun t ht => (hr t ⟨ht.1,ht.2.trans hu⟩).1,hi,hz,
    fun t ht => (mul_pos hc ht.1).trans_le (H.rate_bound hj ⟨ht.1.le,ht.2⟩),
    H.unique_crossing hj hc hi hz⟩

end ThreeBody.Release
