module

public import ThreeBody.Spread

/-! # A uniform interior lower bound on every squared separation -/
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


variable {M s a b η : ℝ}

def Modulus (M : ℝ) (x : ℝ → E) :=
  ∀ a ∈ unit, ∀ b ∈ unit, a ≤ b → ‖x b-x a‖^2 ≤ M*(b-a)

lemma Kinetic.modulus {x : ℝ → E} {p : E} {K : ℝ} (H : Kinetic p x K)
    (hk : 2*K ≤ M) : Modulus M x := by
  intro a ha b hb hab
  apply (H.chord _ ha _ hb hab).trans
  linarith only [mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hab)]

omit [InnerProductSpace ℝ E] in
lemma add_sq (x y : E) : ‖x+y‖^2 ≤ 2*‖x‖^2 + 2*‖y‖^2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  linarith only [hh,sq_nonneg (‖x‖-‖y‖)]

def gain (z M : ℝ) := 2+4*M*(1+z^2)

lemma impact_upper (D : Euler ι) (i : ι) (hδ : 0 ≤ δ) (hm : 0 ≤ M)
    (hx : Modulus M P.x) (hy : Modulus M P.y)
    (ha : a ∈ unit) (hb : b ∈ unit) (hs : a ≤ b) (he : b-a ≤ η)
    (hsq : D.distSq δ (P.x a) (P.y a) i ≤ η) :
    D.distSq δ (P.x b) (P.y b) i ≤ gain (D.z i) M * η := by
  have hx' := (hx _ ha _ hb hs).trans (mul_le_mul_of_nonneg_left he hm)
  have hy' := (hy _ ha _ hb hs).trans (mul_le_mul_of_nonneg_left he hm)
  have hf := add_sq (P.x a + D.z i • P.y a) ((P.x b-P.x a) + D.z i • (P.y b-P.y a))
  rw [show P.x a + D.z i • P.y a + (P.x b-P.x a + D.z i • (P.y b-P.y a)) =
          P.x b + D.z i • P.y b by module] at hf
  have hg := add_sq (P.x b-P.x a) (D.z i • (P.y b-P.y a))
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hg
  unfold Euler.distSq Euler.sep at hsq ⊢
  unfold gain
  linarith only [hf,hg,hδ,hx',mul_le_mul_of_nonneg_left hy' (sq_nonneg (D.z i)),hsq]

lemma sample_sq {u k C B : ℝ} (hu : 0 < u) (hk : 0 < k)
    (he : 0 < η) (hl : η*(k/Real.sqrt u ^ 3) ≤ B) (hh : u ≤ C*η) :
    k^2 ≤ B^2*C^3*η := by
  have hp := Real.sqrt_pos.mpr hu
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < Real.sqrt u ^ 3)] at hl
  have hsq := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,mul_pow,← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt hu.le] at hsq
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
  linarith only [hsq,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hh 3) (sq_nonneg B)]

def spanBound (a : ℝ) := 1/a + 2/(1-a)

theorem separation (H : Fan D δ k 1 P) (i : ι) (hδ : 0 ≤ δ) (hm : 0 ≤ M)
    (hx : Modulus M P.x) (hy : Modulus M P.y) (ha : a ∈ inside)
    (he : 0 < η) (hw : η < (1-a)/2)
    (hd : D.distSq δ (P.x a) (P.y a) i ≤ η) :
    (k*D.c i)^2 ≤ (spanBound a)^2*(gain (D.z i) M)^3*η := by
  have hb : a+η < 1 := by linarith only [ha.2,hw]
  obtain ⟨t,ht,hh⟩ := H.sample ha.1 hb (lt_add_of_pos_right a he)
  have ht' : t ∈ inside := ⟨ha.1.trans ht.1,ht.2.trans hb⟩
  have hu := (H.flow t ht').safe i
  have hc := D.pos i
  apply sample_sq hu (mul_pos H.scale hc) he
  · have hl : D.weight δ k (P.x t) (P.y t) i ≤ (D.matrix δ k (P.x t) (P.y t)).a := by
      apply Finset.single_le_sum (f := D.weight δ k (P.x t) (P.y t)) _ (Finset.mem_univ i)
      intro j _
      have hp := D.pos j
      have hk := H.scale
      unfold Euler.weight
      positivity
    rw [add_sub_cancel_left] at hh
    apply (mul_le_mul_of_nonneg_left hl he.le).trans
    apply hh.trans
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha.2)]
    linarith only [hw]
  exact impact_upper D i hδ hm hx hy (Ioo_subset_Icc_self ha)
    (Ioo_subset_Icc_self ht') ht.1.le (by linarith only [ht.2]) hd


theorem regular_limit {α : Type*} {f : Filter α} [f.NeBot] {x y : E}
    {d l : α → ℝ} {Q : α → Path E} (H : ∀ n, Fan D (d n) (l n) 1 (Q n))
    (hd : ∀ n, 0 ≤ d n) (hm : 0 ≤ M) (ha : a ∈ inside)
    (hx : ∀ n, Modulus M (Q n).x) (hy : ∀ n, Modulus M (Q n).y)
    (hx' : Tendsto (fun n => (Q n).x a) f (𝓝 x))
    (hy' : Tendsto (fun n => (Q n).y a) f (𝓝 y))
    (hd' : Tendsto d f (𝓝 0)) (hl : Tendsto l f (𝓝 k)) (hk : 0 < k) :
    D.Regular x y := by
  intro i
  by_contra! h
  have he : ‖x + D.z i • y‖ = 0 := le_antisymm h (norm_nonneg _)
  have hz : Tendsto (fun n => D.distSq (d n) ((Q n).x a) ((Q n).y a) i) f (𝓝 0) := by
    simpa only [Euler.distSq,Euler.sep,he,zero_pow (by decide : 2 ≠ 0),zero_add] using
      hd'.add ((hx'.add (hy'.const_smul (D.z i))).norm.pow 2)
  let B := (spanBound a)^2*(gain (D.z i) M)^3
  have hu : (k*D.c i)^2 ≤ B*0 := by
    have hb : Tendsto (fun x => B*x) (𝓝[>] 0) (𝓝 (B*0)) :=
      ((continuous_const (y := B)).mul continuous_id).continuousWithinAt.tendsto
    apply ge_of_tendsto hb
    filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.mpr ha.2))] with η hη
    apply le_of_tendsto ((hl.mul_const (D.c i)).pow 2)
    filter_upwards [hz.eventually (gt_mem_nhds hη.1)] with n hn
    exact separation (H n) i (hd n) hm (hx n) (hy n) ha hη.1 hη.2 hn.le
  rw [mul_zero] at hu
  exact (sq_pos_of_pos (mul_pos hk (D.pos i))).not_ge hu

end Variational

end ThreeBody
