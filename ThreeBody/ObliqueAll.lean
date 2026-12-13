module

public import ThreeBody.ObliqueMultiplier

/-! # One gap expansion for all nonflat starting triangles under the reduced laws -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma root_value (hs : 0 < s) (hl : 0 < lam) (z : ℝ) :
    3*lam*√(2/s)*(5*π/32) * √((1+|z|)/s) =
      15*π*lam/(16*s) * √((1+|z|)/2) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (1+|z|)/s),
    mul_pow (15*π*lam/(16*s)),Real.sq_sqrt (by positivity : 0 ≤ (1+|z|)/2),
    mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2/s)]
  field_simp
  ring

def predicted (P : Track) (s lam M : ℝ) :=
  15*π*lam/(16*s) * √((1+|P.C 0|)/2) * factor P M

namespace Angle
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M : ℝ}
variable (A : Angle L p s lam K Tmax M c)
include A

lemma signed_err :
    Tendsto (fun i => (signed (p i) - predicted (p i) s lam M) / (p i).ε) L (𝓝 0) := by
  have hs := A.strength
  have hp : 0 < (1+|c|)/s := by positivity
  have hh := A.weighted_root.add
    (A.impulse_expansion.mul ((A.initial.abs.const_add 1).div_const s).sqrt)
  rw [zero_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards [A.stable,A.divisor_lim.eventually (lt_mem_nhds (sq_pos_of_pos hs)),
    A.multiplier_lim.eventually (lt_mem_nhds hp)] with i N hd hm
  rw [N.root_identity hd hm,predicted,← root_value hs A.grav]
  unfold torque
  ring

lemma predicted_lim :
    Tendsto (fun i => predicted (p i) s lam M) L
      (𝓝 (15*π*lam/(16*s) * √((1+|c|)/2) * c)) :=
  (((A.initial.abs.const_add 1).div_const 2).sqrt.const_mul (15*π*lam/(16*s))).mul A.factor_lim

lemma signed_lim :
    Tendsto (fun i => signed (p i)) L (𝓝 (15*π*lam/(16*s) * √((1+|c|)/2) * c)) := by
  simpa only [zero_add,sub_add_cancel] using (A.remove_scale A.signed_err).add A.predicted_lim

lemma gap_err :
    Tendsto (fun i => ((p i).a (p i).T / (p i).ε^6 -
      (15*π*lam/(16*s))^2 * ((1+|(p i).C 0|)/2) * factor (p i) M ^ 2) / (p i).ε)
      L (𝓝 0) := by
  have hh := A.signed_err.mul (A.signed_lim.add A.predicted_lim)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [A.stable] with i N
  rw [div_mul_eq_mul_div,mul_comm (signed (p i) - predicted (p i) s lam M),
    ← sq_sub_sq,N.signed_sq,predicted,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ (1+|(p i).C 0|)/2)]

end Angle

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

/-- The signed error is o(ε) after division of the square root by ε³.
Zero side at a binary gives a single statement on both branches. -/
theorem signed_expansion :
    Tendsto (fun i => (side (p i) * √((p i).a (p i).T) / (p i).ε^3 -
      15*π*lam/(16*s) * √((1+|(p i).C 0|)/2) * factor (p i) M) / (p i).ε) L (𝓝 0) := by
  apply A.by_angle
  exact fun _ _ _ B => B.signed_err

theorem gap_expansion :
    Tendsto (fun i => ((p i).a (p i).T / (p i).ε^6 -
      (15*π*lam/(16*s))^2 * ((1+|(p i).C 0|)/2) * factor (p i) M ^ 2) / (p i).ε)
      L (𝓝 0) := by
  apply A.by_angle
  exact fun _ _ _ B => B.gap_err

theorem gap_leading :
    Tendsto (fun i => (p i).a (p i).T / (p i).ε^6 -
      (15*π*lam/(16*s))^2 * ((1+|(p i).C 0|)/2) * (p i).C 0 ^ 2) L (𝓝 0) := by
  apply A.by_angle
  intro l c _ B
  have ht := ((B.initial.abs.const_add 1).div_const 2).const_mul ((15*π*lam/(16*s))^2)
  have hh := (B.signed_lim.pow 2).sub (ht.mul (B.initial.pow 2))
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (1+|c|)/2),sub_self] at hh
  apply hh.congr'
  filter_upwards [B.stable] with i N
  rw [N.signed_sq]

end Window

end ThreeBody.Release.Oblique
