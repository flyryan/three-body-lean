module

public import ThreeBody.ObliqueSite

/-! # The sixth-power close gap for noncollinear releases -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma impulse_value (hs : 0 < s) (lam c d : ℝ) :
    3*lam*c*d * Power.second.value s = 3*lam*c*d * √(2/s) * (5*π/32) := by
  unfold Power.Kernel.value
  rw [show Power.second.mass = 5*π/32 by rfl]
  linear_combination c*d * Power.torque_value hs lam

lemma gap_value (hs : 0 < s) (hc : c < 1) (hh : c^2 + d^2 = 1) (lam : ℝ) :
    (3*lam*c*d * √(2/s) * (5*π/32))^2 / (s-s*c) =
      (15*π*lam/(16*s))^2 * c^2 * (1+c)/2 := by
  have hn := sub_pos.mpr (mul_lt_of_lt_one_right hs hc)
  rw [← Power.gap_value hs lam]
  set u := 3 * lam * √(2/s) * (5*π/32)
  have he : 3*lam*c*d * √(2/s) * (5*π/32) = u * c * d := by unfold u; ring
  rw [he,mul_pow,show d^2 = 1-c^2 by linarith only [hh]]
  field_simp
  ring

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ}
variable (A : Family L p s lam K Tmax c d)
include A

lemma derivative_match (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    Tendsto (fun i => drive (p i) (x i) - 3*lam*c*d * rate (p i) s 2 (x i)) L (𝓝 0) := by
  apply A.by_site hx
  intro l z r h B
  have hd := B.drive_lim.sub ((B.moment_lim (by decide : (2:ℕ) ≠ 0)).const_mul (3*lam*c*d))
  rwa [sub_self] at hd

lemma mul_duration {y : ι → ℝ} (hy : Tendsto y L (𝓝 0)) :
    Tendsto (fun i => y i * (p i).T) L (𝓝 0) := by
  apply hy.zero_mul_isBoundedUnder_le
  refine ⟨Tmax,?_⟩
  change ∀ᶠ i in L, ‖(p i).T‖ ≤ Tmax
  filter_upwards [A.near] with i N
  rw [Real.norm_eq_abs,abs_of_pos N.time]
  exact N.cap

lemma at_end {n : ℕ} (B : Power.Kernel n) :
    Tendsto (fun i => B.clock s ((p i).u (p i).T)) L (𝓝 (B.value s)) :=
  (B.clock_limit A.strength).comp A.speed_top

/-- The close-pair angular momentum at alignment, normalized by ε³. -/
theorem impulse_limit :
    Tendsto (fun i => (p i).H (p i).T / (p i).ε^3) L
      (𝓝 (3*lam*c*d * √(2/s) * (5*π/32))) := by
  have hh := A.near.mono fun _ N => N.difference (3*lam*c*d)
  obtain ⟨x,hx,he⟩ := select_points hh
  have hz := A.mul_duration (A.derivative_match hx)
  have hv := hz.add ((A.at_end Power.second).const_mul (3*lam*c*d))
  rw [zero_add,impulse_value A.strength] at hv
  refine hv.congr' ?_
  filter_upwards [he] with i hi
  rw [← hi,sub_add_cancel]

/-- The angular factor is c²(1+c)/2. No positive lower bound for the
terminal separation is assumed. -/
theorem gap_limit :
    Tendsto (fun i => (p i).a (p i).T / (p i).ε^6) L
      (𝓝 ((15*π*lam/(16*s))^2 * c^2 * (1+c)/2)) := by
  have hd := A.radial_end.const_sub s
  have ht := sub_pos.mpr (mul_lt_of_lt_one_right A.strength A.angle.2)
  have hg := (A.impulse_limit.pow 2).div hd ht.ne'
  rw [gap_value A.strength A.angle.2 A.circle] at hg
  apply hg.congr'
  filter_upwards [A.near,hd.eventually (lt_mem_nhds ht)] with i N hi
  have he := N.small
  have ha := N.positive
  have hh : 0 < (p i).H (p i).T ^ 2 / (p i).a (p i).T := by
    change 0 < s - radial (p i) s (p i).T at hi
    rwa [radial,sub_sub_cancel] at hi
  have hn := (pos_of_mul_pos_left ((div_pos_iff_of_pos_right ha).mp hh |>.trans_eq
    (sq ((p i).H (p i).T))) N.H_nonneg).ne'
  simp only [Pi.div_apply,radial,sub_sub_cancel]
  field_simp

end Family

end ThreeBody.Release.Oblique
