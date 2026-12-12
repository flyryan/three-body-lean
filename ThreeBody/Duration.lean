module

public import ThreeBody.NewtonLimit

/-! # A nontrivial zero-energy arc cannot collapse to zero duration in the limit -/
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


lemma chord_upper {x y v w : ℝ → E} {J g : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ inside) (hb : b ∈ inside) (hab : a < b)
    (dx : ∀ t ∈ inside, HasDerivAt x (v t) t)
    (dy : ∀ t ∈ inside, HasDerivAt y (w t) t)
    (dj : ∀ t ∈ inside, HasDerivAt J (g t) t)
    (hh : ∀ t ∈ inside, ‖v t‖^2 + ‖w t‖^2 ≤ 2*g t) :
    ‖x b - x a‖^2 + ‖y b - y a‖^2 ≤ 2*(b-a)*(J b-J a) := by
  let u := x b - x a
  let z := y b - y a
  let r := b-a
  let f (t : ℝ) := 2*r^2*J t + (‖u‖^2+‖z‖^2)*t - 2*r*(⟪u,x t⟫ + ⟪z,y t⟫)
  have hd (t : ℝ) (ht : t ∈ inside) :
      HasDerivAt f (‖u - r • v t‖^2 + ‖z - r • w t‖^2 +
        r^2*(2*g t - (‖v t‖^2+‖w t‖^2))) t := by
    have hu := (hasDerivAt_const t u).inner ℝ (dx t ht)
    have hz := (hasDerivAt_const t z).inner ℝ (dy t ht)
    convert! (((dj t ht).const_mul (2*r^2)).add
      ((hasDerivAt_id' t).const_mul (‖u‖^2+‖z‖^2))).sub
      ((hu.add hz).const_mul (2*r)) using 1
    simp only [norm_sub_sq_real,real_inner_smul_right,norm_smul, Real.norm_eq_abs,
      mul_pow,sq_abs,inner_zero_left]
    ring
  have hle := mono_open hd (fun t ht => add_nonneg
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hh t ht)))) ha hb hab.le
  have hu : ⟪u,x b⟫ - ⟪u,x a⟫ = ‖u‖^2 := by
    rw [← inner_sub_right]; exact real_inner_self_eq_norm_sq _
  have hz : ⟪z,y b⟫ - ⟪z,y a⟫ = ‖z‖^2 := by
    rw [← inner_sub_right]; exact real_inner_self_eq_norm_sq _
  change ‖u‖^2 + ‖z‖^2 ≤ 2*(b-a)*(J b-J a)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  unfold f r at hle
  linarith only [hle,congrArg (fun t => (b-a)*t) hu,congrArg (fun t => (b-a)*t) hz]


lemma potential_split {ε : ℝ} (he : 0 < ε) (hk : 0 < k) {x y : E}
    (h : ∀ i, 0 < D.distSq δ x y i) :
    k * D.soft δ x y ≤ k * D.U / ε + ε^2 * (D.matrix δ k x y).a := by
  simp only [Euler.soft,Euler.U,Euler.matrix,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hr := Real.sqrt_pos.mpr (h i)
  have hc := D.pos i
  unfold Euler.weight
  rw [← mul_div_assoc]
  rcases le_total ε (Real.sqrt (D.distSq δ x y i)) with h|h
  · exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_left (by positivity) he h)
      (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  field_simp
  exact pow_le_pow_left₀ hr.le h 2

lemma small_duration {a b ε : ℝ} (H : Fan D δ k 1 P)
    (hz : ∀ t ∈ inside, P.energy2 t = 2*(k * D.soft δ (P.x t) (P.y t)))
    (ha : a ∈ inside) (hb : b ∈ inside) (hab : a < b) (he : 0 < ε) :
    ‖P.x b-P.x a‖^2+‖P.y b-P.y a‖^2 ≤
      2*(b-a)*(k*D.U/ε * (b-a)+ ε^2*(1/a+1/(1-b))) := by
  let J (t : ℝ) := k*D.U/ε*t - ε^2*(P.tensor t).a
  let g (t : ℝ) := k*D.U/ε - ε^2*((P.tensor t).flow
    (D.matrix δ k (P.x t) (P.y t))).a
  have dj (t : ℝ) (ht : t ∈ inside) : HasDerivAt J (g t) t := by
    have hd := ((hasDerivAt_id' t).const_mul (k*D.U/ε)).sub
      ((H.jet ht).da.const_mul (ε^2))
    rw [mul_one] at hd
    exact hd
  have hh (t : ℝ) (ht : t ∈ inside) : P.energy2 t ≤ 2*g t := by
    rw [hz t ht]
    simp only [g, Form.flow, Form.sq]
    linarith only [potential_split he H.scale (H.flow t ht).safe,
      mul_nonneg (sq_nonneg ε) (add_nonneg (sq_nonneg (P.tensor t).a) (sq_nonneg (P.tensor t).b))]
  apply (chord_upper ha hb hab (fun t ht => (H.flow t ht).dx)
    (fun t ht => (H.flow t ht).dy) dj hh).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sub_pos.mpr hab).le)
  have lb := (H.a_bound hb).1
  rw [neg_div] at lb
  unfold J
  linarith only [mul_le_mul_of_nonneg_left lb (sq_nonneg ε),
    mul_le_mul_of_nonneg_left (H.a_bound ha).2 (sq_nonneg ε)]

lemma limit_same {Q : ℕ → Path E} {d l : ℕ → ℝ} {x y : ℝ → E} {a b : ℝ}
    (H : ∀ n, Fan D (d n) (l n) 1 (Q n))
    (hz : ∀ n, ∀ t ∈ inside, (Q n).energy2 t =
        2*(l n * D.soft (d n) ((Q n).x t) ((Q n).y t)))
    (hx : ∀ t ∈ unit, Tendsto (fun n => (Q n).x t) atTop (𝓝 (x t)))
    (hy : ∀ t ∈ unit, Tendsto (fun n => (Q n).y t) atTop (𝓝 (y t)))
    (hl : Tendsto l atTop (𝓝 0)) (ha : a ∈ inside) (hb : b ∈ inside) (hab : a < b) :
    x a = x b ∧ y a = y b := by
  have hx' := (hx b (Ioo_subset_Icc_self hb)).sub (hx a (Ioo_subset_Icc_self ha))
  have hy' := (hy b (Ioo_subset_Icc_self hb)).sub (hy a (Ioo_subset_Icc_self ha))
  have hv := (hx'.norm.pow 2).add (hy'.norm.pow 2)
  have h : ‖x b-x a‖^2+‖y b-y a‖^2 ≤ 0 := by
    let f (k ε : ℝ) := 2*(b-a)*(k*D.U/ε * (b-a)+ ε^2*(1/a+1/(1-b)))
    have hc : Continuous (f 0) := by
      simp only [f,zero_mul,zero_div,zero_add]
      fun_prop
    rw [show (0:ℝ) = f 0 0 by simp [f]]
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hc' : Continuous (fun k => f k ε) := by unfold f; fun_prop
    exact le_of_tendsto_of_tendsto' hv ((hc'.tendsto 0).comp hl)
      (fun n => small_duration (H n) (hz n) ha hb hab hε)
  have hh (p q : E) (h : ‖q-p‖^2 ≤ 0) : p = q :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))).symm
  exact ⟨hh _ _ ((le_add_of_nonneg_right (sq_nonneg _)).trans h),
    hh _ _ ((le_add_of_nonneg_left (sq_nonneg _)).trans h)⟩

end Variational

end ThreeBody
