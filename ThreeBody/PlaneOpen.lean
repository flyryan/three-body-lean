module

public import ThreeBody.PlaneGap

/-! # Brouwer invariance of domain for continuous injections of the whole plane -/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ThreeBody.PlaneMap
variable {f g : ℂ → ℂ} {r : ℝ} {x y : ℂ}

/-- On the small disk this compares the value to the desired target.
On the circle of radius twice r it compares opposite points. -/
def test (f : ℂ → ℂ) (x y : ℂ) (r : ℝ) (z : ℂ) :=
  gap f x r z - (1-weight r z) • (y-f x)

theorem test_zero (hc : Continuous f) (x y : ℂ) (hr : 0 < r) :
    ∃ z : ℂ, ‖z‖ < 3*r ∧ test f x y r z = 0 := by
  have ha : Continuous (test f x y r) := by
    unfold test
    apply (gap_cont hc x r).sub
    unfold weight
    fun_prop
  have ho (z : ℂ) (hz : z ∈ sphere 0 (2*r)) : test f x y r (-z) = - test f x y r z := by
    simp only [test,gap,weight_circle hr hz,weight_circle hr (negative_circle hz),
      one_smul,sub_self,zero_smul,sub_zero,sub_neg_eq_add,← sub_eq_add_neg,neg_sub]
  obtain ⟨z,hz,he⟩ := odd_zero (by linarith : 0 < 2*r) (by linarith : 2*r < 3*r) ha.continuousOn ho
  exact ⟨z,mem_ball_zero_iff.mp hz,he⟩

theorem local_surjection (hc : Continuous f) (hi : Function.Injective f) (x : ℂ)
    (hr : 0 < r) : ∃ d : ℝ, 0 < d ∧ ball (f x) d ⊆ f '' ball x r := by
  obtain ⟨d,hd,hgap⟩ := separation hc hi x hr
  refine ⟨d,hd,?_⟩
  intro y hy
  obtain ⟨z,hz,he⟩ := test_zero hc x y hr
  have hl : ‖z‖ < r := by
    by_contra! h
    have hh := hgap z h hz.le
    rw [sub_eq_zero.mp he,norm_smul,Real.norm_of_nonneg
      (sub_nonneg.mpr (weight_range r z).2)] at hh
    have hw := mul_le_of_le_one_left (norm_nonneg (y-f x))
      (sub_le_self 1 (weight_range r z).1)
    exact (mem_ball_iff_norm.mp hy).not_ge (hh.trans hw)
  refine ⟨x+z,mem_ball_iff_norm.mpr (by rwa [add_sub_cancel_left]),?_⟩
  rw [test,gap,weight_small hr hl.le,zero_smul,sub_zero,sub_zero,one_smul,sub_eq_zero] at he
  exact sub_left_injective he

theorem plane_open (hc : Continuous f) (hi : Function.Injective f) : IsOpenMap f := by
  intro s hs
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hs x hx
  obtain ⟨d,hd,he⟩ := local_surjection hc hi x hr
  exact ⟨d,hd,he.trans (Set.image_mono h)⟩

theorem plane_embedding (hc : Continuous f) (hi : Function.Injective f) :
    Topology.IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hc hi (plane_open hc hi)

end ThreeBody.PlaneMap
