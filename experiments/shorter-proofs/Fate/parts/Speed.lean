/-! ## Testing the kinetic energy against the scalar observation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Binary.Path

lemma Ordinary.cauchy {P : Path} {t : ℝ} (o : P.Ordinary t) :
    P.J t ^ 2 ≤ P.I t * (2*(P.e + (P.μ*P.k*(P.r t)⁻¹ + P.U t))) := by
  rw [←o.kinetic]
  have hm := P.μ_pos
  have hn := P.ν_pos
  have h : |P.J t| ≤ P.μ*(‖P.X t‖*‖P.v t‖) + P.ν*(‖P.Y t‖*‖P.w t‖) := by
    unfold J H
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hm,abs_of_pos hn]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hm.le)
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hn.le)
  rw [←sq_abs (P.J t)]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ?_
  unfold I
  linear_combination P.μ*P.ν * sq_nonneg (‖P.X t‖*‖P.w t‖-‖P.Y t‖*‖P.v t‖)

end ThreeBody.Space.Binary.Path

namespace ThreeBody.Space.Tail.Run
open Sundman
variable (x : Run) {t a b : ℝ}

lemma cauchy (ht : 0 ≤ t) (h : ordinary (x.f t)) : (x.J t/x.q t)^2 ≤ 2*(x.e+x.U t) := by
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos (x.qpos ht)),x.qsq ht,mul_comm,
    ←x.frameI,x.rate ht h,x.force]
  exact (x.regular ht h).cauchy

/-- If the exterior coefficient lies below the universal potential bound,
any second realization has too little energy to disperse into three bodies. -/
theorem gap (m : Model x.p a b) (h : b < kappa x.M) : 2*x.e < a^2 := by
  by_contra! he
  apply h.not_ge
  refine m.upper (F := x.p) (V := x.J) (Eventually.of_forall fun _ => le_rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨r,c,n⟩ := x.lawsAt ht.le
  refine ⟨r,c,?_⟩
  filter_upwards [n,self_mem_nhdsWithin] with s hs st
  have h₀ := lt_trans ht (show t < s from st)
  refine ⟨_,?_,x.accel h₀ hs⟩
  exact (potential x.M hs (x.pos h₀.le)).trans
    (mul_le_mul_of_nonneg_left (by unfold U; linarith only [he]) (x.qpos h₀.le).le)

theorem away (m : Model x.p a b) (h : b < kappa x.M) :
    ∃ δ > 0, ∀ᶠ t in atTop, ordinary (x.f t) → δ < x.U t := by
  obtain ⟨k,hk,hl⟩ := exists_between (x.gap m h)
  refine ⟨(k-2*x.e)/2,by linarith only [hk],?_⟩
  filter_upwards [eventually_ge_atTop 0,(m.first.pow 2).eventually (lt_mem_nhds hl)] with t ht hu
  intro ho
  have hi : k < (x.J t / x.q t)^2 := hu
  linarith only [hi,x.cauchy ht ho]

end ThreeBody.Space.Tail.Run
end
end
