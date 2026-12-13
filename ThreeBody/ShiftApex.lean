module

public import ThreeBody.BentTriangle

/-! # Perturbing the apex parallel to the base -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E} {s b T τ : ℝ}

def shift (Q : Bodies E) (u : ℝ) := (Q.1-u • rightGap Q,Q.2.1,Q.2.2)

lemma gap_inner (Q : Bodies E) :
    gap Q = -2*⟪leftGap Q,rightGap Q⟫-d23 Q := by
  unfold gap d12 d13 d23
  rw [← gap_sum,norm_add_sq_real]
  unfold leftGap rightGap
  ring

lemma gap_shift (Q : Bodies E) (u : ℝ) :
    gap (shift Q u) = gap Q - 2*u*d23 Q := by
  have h : leftGap (shift Q u) = leftGap Q + u • rightGap Q := by
    unfold leftGap shift; dsimp; abel
  rw [gap_inner,gap_inner,h,show rightGap (shift Q u) = rightGap Q from rfl,
    show d23 (shift Q u) = d23 Q from rfl,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold rightGap d23
  ring

lemma shift_tendsto (Q : Bodies E) (s : ℝ) :
    Tendsto (fun u => shift Q (s*u)) (𝓝[>] 0) (𝓝 Q) := by
  have hc : Continuous (fun u : ℝ => shift Q (s*u)) := by
    unfold shift
    fun_prop
  simpa [shift] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem actual_crossings [CompleteSpace E] (hm : M.m₂ ≠ M.m₃) (hq : triangle Q)
    (he : gap Q = 0) (hb : base Q ≠ 0) (hτ : 0 < τ) :
    ∃ T ∈ Ioo 0 τ, ∀ᶠ u in 𝓝[>] (0:ℝ),
      Reverses M (base Q) ((M.m₃-M.m₂)*base Q) T
        (shift Q ((M.m₃-M.m₂)*base Q*u)) := by
  obtain ⟨T,hT,h⟩ := isosceles_near hm hq he hb hτ
  let s := (M.m₃-M.m₂)*base Q
  have hs : s ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hm.symm) hb
  have hd : 0 < d23 Q := pow_pos (Sundman.ordinary_triangle M hq).2.1 _
  refine ⟨T,hT,?_⟩
  filter_upwards [(shift_tendsto Q s).eventually h,self_mem_nhdsWithin] with u hu hp
  apply hu
  change 0 < u at hp
  change s*gap (shift Q (s*u)) < 0
  rw [gap_shift,he]
  linarith only [mul_pos (mul_pos (sq_pos_of_ne_zero hs) hp) hd]

/-- There are strictly scalene releases in any prescribed neighborhood
of the reference triangle, and the crossing beats any positive deadline. -/
theorem exists_near [CompleteSpace E] (hm : M.m₂ ≠ M.m₃) (hq : triangle Q)
    (he : gap Q = 0) (hb : base Q ≠ 0) (hτ : 0 < τ)
    {N : Set (Bodies E)} (hN : N ∈ 𝓝 Q) :
    ∃ T ∈ Ioo 0 τ, ∃ X ∈ N, Reverses M (base Q) ((M.m₃-M.m₂)*base Q) T X := by
  obtain ⟨T,hT,h⟩ := actual_crossings hm hq he hb hτ
  obtain ⟨u,hu,hc⟩ := (((shift_tendsto Q ((M.m₃-M.m₂)*base Q)).eventually hN).and h).exists
  exact ⟨T,hT,_,hu,hc⟩

end ThreeBody.Release
