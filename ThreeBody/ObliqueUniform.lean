module

public import ThreeBody.ObliqueDrift

/-! # Sampled limits and the unbounded speed at the terminal alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ}
variable (A : Family L p s lam K Tmax c d)
include A

lemma restrict {l : Filter ι} (hl : l ≤ L) : Family l p s lam K Tmax c d :=
  ⟨A.strength,A.grav,A.bound,A.angle,A.sine,A.circle,A.tracks.filter_mono hl,
    A.thin.mono_left hl,A.cos_limit.mono_left hl,A.sin_limit.mono_left hl,
    fun δ hδ => (A.close δ hδ).filter_mono hl⟩

lemma thin_cube : Tendsto (fun i => (p i).ε^3) L (𝓝 0) := by
  simpa using A.thin.pow 3

lemma small_limit {y : ι → ℝ} {B : ℝ}
    (hy : ∀ᶠ i in L, |y i| ≤ (p i).ε^3 * B * Tmax) :
    Tendsto y L (𝓝 0) := by
  have hu := (A.thin_cube.mul_const B).mul_const Tmax
  rw [zero_mul,zero_mul] at hu
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => abs_nonneg _) hy)

lemma H_zero (hx : ∀ᶠ i in L, x i ∈ Icc 0 (p i).T) :
    Tendsto (fun i => (p i).H (x i)) L (𝓝 0) := by
  apply A.small_limit (B := K^3)
  filter_upwards [A.near,hx] with i N ht
  exact N.H_small ht

lemma drift_zero (hx : ∀ᶠ i in L, x i ∈ Icc 0 (p i).T) :
    Tendsto (fun i => drift (p i) s (x i)) L (𝓝 0) := by
  apply A.small_limit (B := 4*K^2)
  filter_upwards [A.near,hx] with i N ht
  exact N.drift_small ht

lemma X_limit (hx : ∀ᶠ i in L, x i ∈ Icc 0 (p i).T) :
    Tendsto (fun i => X (p i) s (x i)) L (𝓝 (s*c)) := by
  have hh := A.small_limit (B := margin s K Tmax)
    (y := fun i => X (p i) s (x i) - s * (p i).C 0) (by
      filter_upwards [A.near,hx] with i N ht
      exact N.X_small ht)
  simpa only [sub_add_cancel,zero_add] using hh.add (A.cos_limit.const_mul s)

lemma Y_limit (hx : ∀ᶠ i in L, x i ∈ Icc 0 (p i).T) :
    Tendsto (fun i => Y (p i) s (x i)) L (𝓝 (s*d)) := by
  have hh := A.small_limit (B := margin s K Tmax)
    (y := fun i => Y (p i) s (x i) - s * (p i).S 0) (by
      filter_upwards [A.near,hx] with i N ht
      exact N.Y_small ht)
  simpa only [sub_add_cancel,zero_add] using hh.add (A.sin_limit.const_mul s)

lemma last : ∀ᶠ i in L, (p i).T ∈ Icc 0 (p i).T := A.near.mono fun _ N => N.last

lemma radial_end : Tendsto (fun i => radial (p i) s (p i).T) L (𝓝 (s*c)) := by
  refine (A.X_limit A.last).congr' ?_
  filter_upwards [A.near] with i N
  simp only [X,N.cosine,N.ordinary.2.2.2.2,one_mul,zero_mul,sub_zero]

lemma tangent_end :
    Tendsto (fun i => (p i).H (p i).T * (p i).u (p i).T) L (𝓝 (s*d)) := by
  refine (A.Y_limit A.last).congr' ?_
  filter_upwards [A.near] with i N
  simp only [Y,N.cosine,N.ordinary.2.2.2.2,one_mul,zero_mul,zero_add,tangent]

lemma speed_top : Tendsto (fun i => (p i).u (p i).T) L atTop := by
  apply tendsto_atTop.2
  intro b
  have hz := (A.H_zero A.last).mul_const b
  rw [zero_mul] at hz
  have hp := mul_pos A.strength A.sine
  filter_upwards [A.near,hz.eventually (gt_mem_nhds (half_pos hp)),
    A.tangent_end.eventually (lt_mem_nhds (half_lt_self hp))] with i N h₁ h₂
  exact (lt_of_mul_lt_mul_left (lt_trans h₁ h₂) N.H_nonneg).le

end Family

end ThreeBody.Release.Oblique
