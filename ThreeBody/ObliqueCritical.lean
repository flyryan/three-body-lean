module

public import ThreeBody.ObliqueLayerSide

/-! # The eighth power and the side of a near-perpendicular first alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

lemma layer_gap_value (hs : 0 < s) (lam k : ℝ) :
    (3*lam * √(2/s) * (5*π/32) * k)^2 / s = (15*π*lam/(16*s))^2 * k^2 / 2 := by
  rw [← Power.gap_value hs lam]
  field_simp

namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

/-- The leading coefficient may vanish. The statement also covers a terminal
binary without evaluating any angle or radial speed there. -/
theorem gap_limit :
    Tendsto (fun i => (p i).a (p i).T / (p i).ε^8) L
      (𝓝 ((15*π*lam/(16*s))^2 * (v + 7*M/16)^2 / 2)) := by
  have hd := A.endpoint_zero.const_sub s
  rw [sub_zero] at hd
  have hh := (A.impulse_limit.pow 2).div hd A.strength.ne'
  rw [layer_gap_value A.strength] at hh
  apply hh.congr'
  filter_upwards [A.band,hd.eventually (lt_mem_nhds A.strength)] with i N h
  have he := N.small
  have hp : 0 < s-endpointRadial (p i) s := h
  rw [Pi.div_apply,div_pow,N.endpoint_identity]
  field_simp

theorem positive_side (h : 0 < v + 7*M/16) :
    ∀ᶠ i in L, 0 < (p i).a (p i).T ∧ (p i).C (p i).T = 1 := by
  have := A.strength
  have := A.grav
  have hp : 0 < 3*lam * √(2/s) * (5*π/32) * (v + 7*M/16) := by positivity
  filter_upwards [A.steady,A.impulse_limit.eventually (lt_mem_nhds hp)] with i N hh
  have he := (div_pos_iff_of_pos_right (pow_pos N.small 4)).mp hh
  obtain ⟨ha,ho⟩ := N.orientation he.ne'
  refine ⟨ha,(N.final_sign ha).resolve_right ?_⟩
  intro hc
  rw [hc,neg_one_mul] at ho
  exact he.not_ge (neg_pos.mp ho).le

theorem negative_side (h : v + 7*M/16 < 0) :
    ∀ᶠ i in L, 0 < (p i).a (p i).T ∧ (p i).C (p i).T = -1 := by
  have := A.strength
  have := A.grav
  have hp : 3*lam * √(2/s) * (5*π/32) * (v + 7*M/16) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) h
  filter_upwards [A.steady,A.impulse_limit.eventually (gt_mem_nhds hp)] with i N hh
  have he := (div_lt_iff₀ (pow_pos N.small 4)).mp hh
  rw [zero_mul] at he
  obtain ⟨ha,ho⟩ := N.orientation he.ne
  refine ⟨ha,(N.final_sign ha).resolve_left ?_⟩
  intro hc
  rw [hc,one_mul] at ho
  exact he.not_ge ho.le

/-- A family of genuine binaries in this layer must have this limiting slope.
The converse would require control of smaller angular offsets. -/
theorem binary_slope [L.NeBot] (h : ∀ᶠ i in L, (p i).a (p i).T = 0) :
    v = -7*M/16 := by
  rcases lt_trichotomy (v + 7*M/16) 0 with hn | hz | hp
  · obtain ⟨i,he,hh⟩ := (h.and (A.negative_side hn)).exists
    exact False.elim (hh.1.ne' he)
  · linarith only [hz]
  obtain ⟨i,he,hh⟩ := (h.and (A.positive_side hp)).exists
  exact False.elim (hh.1.ne' he)

end Layer

end ThreeBody.Release.Oblique
