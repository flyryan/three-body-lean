module

public import ThreeBody.PhysicalArc

/-! # No loss of rank as the terminal triangle flattens, even at binary endpoints -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Euler ι} {P : Path E} {δ k T : ℝ}


variable {Q : ℕ → Path E} {τ : ℕ → ℝ} {t : ℝ}

lemma Convergence.radial (H : Convergence D k P Q) (ht : t ∈ inside) :
    Tendsto (fun n => (Q n).radial t) atTop (𝓝 (P.radial t)) :=
  ((H.x t (Ioo_subset_Icc_self ht)).inner (H.v t ht)).add
    ((H.y t (Ioo_subset_Icc_self ht)).inner (H.w t ht))

lemma Convergence.zeta (H : Convergence D k P Q) (ht : t ∈ inside) (hi : 0 < P.I t) :
    Tendsto (fun n => (Q n).zeta t) atTop (𝓝 (P.zeta t)) := by
  have hx := H.x t (Ioo_subset_Icc_self ht)
  have hy := H.y t (Ioo_subset_Icc_self ht)
  have ha := hx.norm.pow 2
  have hb := hy.norm.pow 2
  exact ((((ha.mul hb).sub ((hx.inner (𝕜 := ℝ) hy).pow 2))).const_mul 4).div
    ((ha.add hb).pow 2) (pow_ne_zero _ hi.ne')

lemma LimitArc.early (H : LimitArc T P) :
    ∃ a ∈ inside, ∃ b ∈ inside, a < b ∧ 33*b ≤ 1 ∧ 10*P.radial a < P.radial b := by
  let b : ℝ := 1/40
  have hb : b ∈ inside := by constructor <;> norm_num [b]
  have hp := H.time
  have hu := scaled_time hp hb
  have h1 := H.motion.radial_pos hu
  have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ),
      10 * (P.physical T).radial s < (P.physical T).radial (T*b) :=
    (H.motion.initial_limit.const_mul 10).eventually
      (gt_mem_nhds (by simpa only [mul_zero] using h1))
  obtain ⟨s,hs,hs'⟩ := (h2.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT hu.1))).exists
  have ha : s/T < b := (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact hs'.2)
  refine ⟨s/T,⟨div_pos hs'.1 hp,ha.trans hb.2⟩,b,hb,ha,by norm_num [b],?_⟩
  rw [Path.radial_at P hp,Path.radial_eq,mul_left_comm] at hs
  exact lt_of_mul_lt_mul_left hs (inv_nonneg.mpr hp.le)

theorem no_flat_limit (F : ∀ n, Track 0 (τ n) (Q n))
    (H : LimitArc T P) (C : Convergence equal (T^2) P Q) : Unaligned P 1 := by
  obtain ⟨a,ha,b,hb,hab,hb',hD⟩ := H.early
  have hi : 0 < P.I a := by
    have hh := H.motion.I_pos (scaled_time H.time ha)
    simpa only [Path.I,Path.physical,mul_div_cancel_left₀ _ H.time.ne'] using hh
  have hd := (C.radial ha).const_mul 10
  obtain ⟨r,hr,hr'⟩ := exists_between hD
  have he : ∀ᶠ n in atTop, 10*(Q n).radial a < (Q n).radial b := by
    filter_upwards [hd.eventually (gt_mem_nhds hr),
      (C.radial hb).eventually (lt_mem_nhds hr')] with n hn hn'
    exact lt_trans hn hn'
  have hp : 0 < P.detGram a := by
    by_contra! hn
    have hz : P.zeta a < 1/20 := lt_of_le_of_lt
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num : (0:ℝ) ≤ 4) hn) (sq_nonneg (P.I a))) (by norm_num)
    obtain ⟨n,hn',hn''⟩ := (he.and ((C.zeta ha hi).eventually (gt_mem_nhds hz))).exists
    exact (F n).early_obstruction ha.1 hab hb' hn''.le hn'.le
  exact H.spread.rank ha hp

theorem exact_limit [ProperSpace E] (F : ∀ n, Track 0 (τ n) (Q n)) {p q : E}
    (hx : Tendsto (fun n => (Q n).x 1) atTop (𝓝 p))
    (hy : Tendsto (fun n => (Q n).y 1) atTop (𝓝 q))
    (hp : 0 < ‖p‖^2+‖q‖^2) :
    ∃ T P, Motion equal T P ∧ Unaligned P T ∧ P.x T = p ∧ P.y T = q := by
  obtain ⟨T,P,H,he,hf,φ,_,_,C⟩ := cluster F (fun _ => le_rfl) tendsto_const_nhds hx hy hp
  have hu := no_flat_limit (fun n => F (φ n)) H C
  exact ⟨T,P.physical T,H.motion,(H.track hu).physical_free,
    (P.x_end H.time).trans he,(P.y_end H.time).trans hf⟩

/-- Two perpendicular unit vectors suffice. The remaining coordinates may have any dimension. -/
structure BasisPair (e u : E) : Prop where
  first : ‖e‖ = 1
  second : ‖u‖ = 1
  orth : ⟪e,u⟫ = 0

namespace BasisPair
variable {e u : E} (H : BasisPair e u)
include H

lemma gram (a b c d : ℝ) :
    ‖a • e + b • u‖^2 = a^2+b^2 ∧ ‖c • e + d • u‖^2 = c^2+d^2 ∧
      ⟪a • e + b • u,c • e + d • u⟫ = a*c+b*d := by
  have he : ⟪u,e⟫ = 0 := (real_inner_comm _ _).trans H.orth
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,H.first,H.second,
    inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,H.orth,he,
    real_inner_self_eq_norm_sq]
  refine ⟨?_,?_,?_⟩ <;> ring

lemma perturb {a b s : ℝ} (h : 0 < a^2+b^2) (hs : 0 < s) :
    independent (a • e + (-b*s) • u) (b • e + (a*s) • u) := by
  obtain ⟨hx,hy,hz⟩ := H.gram a (-b*s) b (a*s)
  rw [independent,hx,hy,hz]
  convert! sq_pos_of_pos (mul_pos hs h) using 1
  ring

theorem hit [ProperSpace E] {a b : ℝ} (h : 0 < a^2+b^2) :
    ∃ T P, FirstHit equal T P ∧ P.x T = a • e ∧ P.y T = b • e := by
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose τ Q F hx hy using fun n => exact_open (H.perturb h (hd n))
  have hx' : Tendsto (fun n => (Q n).x 1) atTop (𝓝 (a • e)) := by
    have hh := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := a • e)
    simpa only [hx,mul_zero,zero_smul,add_zero] using
      hh.add ((hd'.const_mul (-b)).smul_const u)
  have hy' : Tendsto (fun n => (Q n).y 1) atTop (𝓝 (b • e)) := by
    have hh := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := b • e)
    simpa only [hy,mul_zero,zero_smul,add_zero] using
      hh.add ((hd'.const_mul a).smul_const u)
  have hp : 0 < ‖a • e‖^2+‖b • e‖^2 := by
    simpa only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,H.first,one_pow,mul_one] using h
  obtain ⟨T,P,G,U,he,hf⟩ := exact_limit F hx' hy' hp
  refine ⟨T,P,⟨G,U,?_⟩,he,hf⟩
  simp only [Path.detGram,he,hf,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,H.first,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

end BasisPair
end Variational

end ThreeBody
