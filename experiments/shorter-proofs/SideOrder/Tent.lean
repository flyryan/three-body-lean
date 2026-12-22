module

public import SideOrder.Perturb

/-! # An open set of reversals above a mass-independent height -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Scalene (Plane xy)

def tent (a h : ℝ) : Bodies Plane := (xy 0 h,xy (-a) 0,xy a 0)

def Upset (M : Masses) (X : Bodies E) :=
  d23 X < d13 X ∧ d13 X < d12 X ∧ Lands M X

omit [InnerProductSpace ℝ E] in
lemma short_near (h : d23 Q < d13 Q) : ∀ᶠ X in 𝓝 Q, d23 X < d13 X := by
  have hd : Continuous (d23 (E := E)) := by unfold d23;fun_prop
  have he : Continuous (d13 (E := E)) := by unfold d13;fun_prop
  exact hd.continuousAt.eventually_lt he.continuousAt h

/-- Moving the apex slightly toward the heavier body makes side 1–2
longest initially. At the first lineup, body 2 is in the middle. -/
theorem upset_near {Q : Bodies Plane} (hq : triangle Q) (he : gap Q = 0)
    (hg : d23 Q < d12 Q) (h₁ : M.m₁ ≤ M.m₃) (hm : M.m₂ < M.m₃) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift Q (-u)), Upset M X := by
  have h := Planar.neighborhood hq he hg h₁ hm
  have hb : d23 Q < d13 Q := hg.trans_eq (sub_eq_zero.mp he)
  have hw : Tendsto (fun u : ℝ => shift Q (-u)) (𝓝[>] 0) (𝓝 Q) := by
    simpa only [neg_one_mul] using shift_tendsto Q (-1)
  have hd : 0 < d23 Q := pow_pos (Sundman.ordinary_triangle M hq).2.1 _
  filter_upwards [hw.eventually ((short_near hb).and h).eventually_nhds,self_mem_nhdsWithin]
    with u hu hp
  have hh : 0 < gap (shift Q (-u)) := by
    rw [gap_shift,he]
    linarith only [mul_pos (show 0 < u from hp) hd]
  filter_upwards [hu,gap_cont.continuousAt.eventually (lt_mem_nhds hh)] with X hx hX
  exact ⟨hx.1,sub_pos.mp hX,hx.2⟩

lemma tent_lengths (h : ℝ) :
    d12 (tent 1 h) = 1+h^2 ∧ d23 (tent 1 h) = 4 ∧ d13 (tent 1 h) = 1+h^2 := by
  simp only [d12,d23,d13,tent,xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
    Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

/-- The mass restriction fixes the direction of the change in order.
The height threshold is the same for every such mass triple. -/
theorem short_tent {h : ℝ} (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃)
    (hp : 0 < h) (hb : 3 < h^2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift (tent 1 h) (-u)), Upset M X := by
  have hq : triangle (tent 1 h) := by
    simp only [triangle,Variational.independent,leftGap,rightGap,tent,xy,
      ← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
    norm_num
    nlinarith
  obtain ⟨ha,hd,hc⟩ := tent_lengths h
  exact upset_near hq (sub_eq_zero.mpr (ha.trans hc.symm)) (by rw [hd,ha];linarith) h₁ h₂

theorem tall_tent {h : ℝ} (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃)
    (hp : 0 < h) (hb : 1+2*M.m₃/M.m₁ < h^2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift (tent 1 h) (-u)), Upset M X := by
  apply short_tent h₁ h₂ hp
  have hh : 2 ≤ 2 * M.m₃ / M.m₁ :=
    (le_div_iff₀ M.h₁).mpr (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  linarith

theorem open_upsets (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃) :
    ∃ X : Bodies Plane, ∀ᶠ Y in 𝓝 X, Upset M Y := by
  obtain ⟨u,hu⟩ := (short_tent h₁ h₂ (h := 2) (by norm_num) (by norm_num)).exists
  exact ⟨_,hu⟩

end ThreeBody.Release
