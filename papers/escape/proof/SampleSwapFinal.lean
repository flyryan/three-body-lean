import SampleSwapSmall

/-! The highest power gives an equation for any bounded converging root at infinity. -/
namespace Three.SampleSwap
noncomputable section
open Polynomial Filter Topology
variable {R : Type} [CommRing R]


lemma reversed (φ : R →+* ℝ) (f : Polynomial (Polynomial R)) {t : ℝ} (h : 0<t)
    (a : ℝ) :
    (read (read φ a) t f) * (t⁻¹)^f.natDegree =
    ∑ i ∈ Finset.range (f.natDegree+1),
      (read φ a (f.coeff i)) * (t⁻¹)^(f.natDegree-i) := by
  change (f.eval₂ _ t) * _ = _
  rw [eval₂_eq_sum_range,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have l := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [mul_assoc,show (t⁻¹)^f.natDegree = (t⁻¹)^i*(t⁻¹)^(f.natDegree-i) by
    rw [←pow_add,Nat.add_sub_of_le l],←mul_assoc (t^i),←mul_pow,mul_inv_cancel₀ h.ne',
    one_pow,one_mul]

theorem large {p : Polynomial (Polynomial R)} (hp : p ≠ 0) :
    ∃ q : Polynomial R, q ≠ 0 ∧
    ∀ (φ : R →+* ℝ) {α : Type} {l : Filter α} [l.NeBot] {y t : α → ℝ} {a : ℝ},
      Tendsto y l (𝓝 a) → Tendsto t l atTop →
      (∀ᶠ i in l, read (read φ (t i)) (y i) p = 0) → read φ a q = 0 := by
  let f := exchange p
  refine ⟨f.leadingCoeff,leadingCoeff_ne_zero.mpr (exchange_ne hp),?_⟩
  intro φ α l hl y t a hy ht h
  let d := f.natDegree
  let r := fun n (i : α) => read φ (y i) (f.coeff n) * (t i)⁻¹ ^ (d-n)
  have u : Tendsto (fun i => ∑ n ∈ Finset.range d,r n i) l (𝓝 0) := by
    suffices Tendsto (fun i => ∑ n ∈ Finset.range d,r n i) l
        (𝓝 (∑ _ ∈ Finset.range d,(0:ℝ))) by simpa using this
    refine tendsto_finsetSum _ fun n hn => ?_
    have k := (tendsto_inv_atTop_zero.comp ht).pow (d-n)
    have g := (along φ (f.coeff n) hy).mul k
    rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hn)),mul_zero] at g
    exact g
  have z := u.add (along φ f.leadingCoeff hy)
  rw [zero_add] at z
  apply tendsto_nhds_unique z
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards [h,ht.eventually (eventually_gt_atTop 0)] with i v w
  rw [←reverse_read] at v
  have l := reversed φ f w (y i)
  rw [show read (read φ (y i)) (t i) f = 0 from v,zero_mul,Finset.sum_range_succ,
      Nat.sub_self,pow_zero,mul_one] at l
  exact l

end
end Three.SampleSwap
