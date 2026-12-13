module

public import ThreeBody.ObliqueCubicBinary

/-! # The twelfth power of the initial separation ratio and both exit signs -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

variable {w : ℝ} (G : Profiles L p lam M)
variable (hw : Tendsto (fun i => offset (p i) M) L (𝓝 w))
include G hw

/-- First-alignment gap in the critical cubic window. At equality this
only asserts a smaller gap, which is allowed to vanish exactly. -/
theorem twelfth :
    Tendsto (fun i => (p i).a (p i).T/(p i).ε^12) L
      (𝓝 ((15*π*lam/(16*s))^2 * (w - location M)^2 / 2)) := by
  have hd := (A.layer le_rfl (A.offset_slope hw)).endpoint_zero.const_sub s
  rw [sub_zero] at hd
  have hh := ((A.twelfth_spin G hw).pow 2).div hd A.strength.ne'
  rw [layer_gap_value A.strength] at hh
  apply hh.congr'
  filter_upwards [A.band,hd.eventually (lt_mem_nhds A.strength)] with i N h
  have he := N.small
  have hp : 0 < s-endpointRadial (p i) s := h
  rw [Pi.div_apply,div_pow,N.endpoint_identity]
  field_simp

theorem twelfth_pos (h : location M < w) :
    ∀ᶠ i in L, 0 < (p i).a (p i).T ∧ (p i).C (p i).T = 1 := by
  have := A.strength
  have := A.grav
  have := sub_pos.mpr h
  have hp : 0 < 3*lam * √(2/s) * (5*π/32) * (w - location M) := by positivity
  filter_upwards [(A.layer le_rfl (A.offset_slope hw)).steady,
    (A.twelfth_spin G hw).eventually (lt_mem_nhds hp)] with i N hh
  have he := (div_pos_iff_of_pos_right (pow_pos N.small 6)).mp hh
  obtain ⟨ha,ho⟩ := N.orientation he.ne'
  refine ⟨ha,(N.final_sign ha).resolve_right ?_⟩
  intro hc
  rw [hc,neg_one_mul] at ho
  exact he.not_ge (neg_pos.mp ho).le

theorem twelfth_neg (h : w < location M) :
    ∀ᶠ i in L, 0 < (p i).a (p i).T ∧ (p i).C (p i).T = -1 := by
  have := A.strength
  have := A.grav
  have hp : 3*lam * √(2/s) * (5*π/32) * (w - location M) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h)
  filter_upwards [(A.layer le_rfl (A.offset_slope hw)).steady,
    (A.twelfth_spin G hw).eventually (gt_mem_nhds hp)] with i N hh
  have he := (div_lt_iff₀ (pow_pos N.small 6)).mp hh
  rw [zero_mul] at he
  obtain ⟨ha,ho⟩ := N.orientation he.ne
  refine ⟨ha,(N.final_sign ha).resolve_left ?_⟩
  intro hc
  rw [hc,one_mul] at ho
  exact he.not_ge ho.le

end Window

end ThreeBody.Release.Oblique
