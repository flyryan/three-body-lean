module

public import ThreeBody.LongSpeed

/-! # Two-sided energy and dilation estimates from one reference arc -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


open Variational
variable {p q : E} {Z : ℕ → Path E} {M : ℝ}


variable {R : ℝ → Path E}


/-- The folded test works at every scale, even if the reference
configuration is different from the prescribed endpoint. -/
theorem Flight.duration_estimates (H : Flight D T P) (G : Flight D S Q)
    {u : ℝ} (hu : 0 < u) (he : T = u^3*(2*S)) :
    (P.I T/T-4*u*Q.valueAt D S/3 ≤ P.radial T ∧ P.radial T ≤ P.I T/T) ∧
    (P.I T/(2*T)-4*u*Q.valueAt D S/3 ≤ P.h D T*T ∧ P.h D T*T ≤ P.I T/(2*T)) := by
  have h := H.universal_bound G hu he
  have hg := H.value_lb
  have hl := H.radial_bound
  have hh : P.I T/T = 2*(P.I T/(2*T)) := by ring
  unfold Path.valueAt at h
  unfold Path.spent at hg
  unfold Path.valueAt
  refine ⟨⟨?_,hl⟩,?_,?_⟩ <;> linarith only [h,hg,hl,hh]

namespace Schedule
variable (A : Schedule D p q R)
include A

lemma size (ht : 0 < T) : (R T).I T = ‖p‖^2+‖q‖^2 := by
  rw [Path.I,A.x T ht,A.y T ht]

lemma gram (ht : 0 < T) : (R T).detGram T = ‖p‖^2*‖q‖^2-⟪p,q⟫^2 := by
  rw [Path.detGram,A.x T ht,A.y T ht]

lemma independent_end : independent p q := by
  rw [independent,← A.gram one_pos]
  exact (A.valid _ one_pos).end_rank

lemma ready (ht : 0 < T) :
    (R T).h D T = (R T).energy2 T/2 - D.V p q := by
  rw [Path.h,A.x T ht,A.y T ht]

lemma psize : 0 < ‖p‖^2+‖q‖^2 := A.independent_end.size

lemma potential_pos [Nonempty ι] : 0 < D.V p q := by
  simpa only [A.x _ one_pos,A.y _ one_pos] using (A.valid _ one_pos).end_regular_pos

lemma large_for_short (d : ℝ) (hd : 0 ≤ d) :
    ∃ T > 0, T < 1 ∧ d < (R T).radial T ∧ d < (R T).h D T := by
  let I := ‖p‖^2+‖q‖^2
  let W := (R 1).valueAt D 1
  have hi : 0 < I := A.psize
  have hw : 0 < W := (A.valid 1 one_pos).positive_cost
  let a := d+2*W
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨T,ht,ht'⟩ := exists_between (lt_min one_pos (show 0 < I/(2*a) by positivity))
  obtain ⟨ht1,hh⟩ := lt_min_iff.mp ht'
  obtain ⟨u,hu,he⟩ := clock_root ht (show 0 < 2*(1:ℝ) by norm_num)
  have hu' : u ≤ 1 := by
    by_contra! h
    have h3 := one_lt_pow₀ h (by decide : 3 ≠ 0)
    linarith only [he,h3,ht1]
  have hb : a < I/(2*T) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [(lt_div_iff₀ (by positivity)).mp hh]
  have hI : I/T = 2*(I/(2*T)) := by ring
  have h := (A.valid T ht).duration_estimates (A.valid 1 one_pos) hu he
  rw [A.size ht] at h
  change d+2*W < I/(2*T) at hb
  have hb' : d < I/(2*T)-4*u*W/3 := by
    linarith only [hw,hb,mul_le_of_le_one_left hw.le hu']
  have im : I/(2*T) ≤ I/T := by linarith only [hI,hb,hd,hw]
  refine ⟨T,ht,ht1,(hb'.trans_le (sub_le_sub_right im _)).trans_le h.1.1,?_⟩
  have he' := hb'.trans_le h.2.1
  apply lt_of_mul_lt_mul_right _ ht.le
  exact (mul_le_of_le_one_right hd ht1.le).trans_lt he'

omit A in
lemma long_scale {I V B W ε : ℝ} (hv : 0 < V) (he : 0 < ε) (hi : 0 < I) :
    ∃ u > 1, 4*u*W < 3*ε*(u^3*2) ∧ B < (u^3*2)^2*V ∧ I < u^3*2 := by
  obtain ⟨u,hu⟩ := exists_gt (max 1 (max (W/ε) (max (B/V) I)))
  obtain ⟨hu1,hh⟩ := max_lt_iff.mp hu
  obtain ⟨h2,h3⟩ := max_lt_iff.mp hh
  obtain ⟨h4,h5⟩ := max_lt_iff.mp h3
  have hp := one_pos.trans hu1
  have hh2 := (div_lt_iff₀ he).mp h2
  have hh4 := (div_lt_iff₀ hv).mp h4
  have hum : u^2 < u^3 := by
    linarith only [mul_lt_mul_of_pos_right hu1 (sq_pos_of_pos hp)]
  have hu2 : u < u^3 := lt_trans (by nlinarith only [hu1]) hum
  refine ⟨u,hu1,?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hh2 hp,mul_lt_mul_of_pos_right hum he,
      mul_pos (sq_pos_of_pos hp) he]
  · have h6 : u < (u^3*2)^2 := by nlinarith only [hu2,hu1]
    exact hh4.trans (mul_lt_mul_of_pos_right h6 hv)
  linarith only [h5,hu2,hi]

/-- A sufficiently slow deadline forces an initially expanding launch.
The energy can be made as close to zero from below as desired. -/
theorem small_negative [Nonempty ι] {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) :
    ∃ T > L, (R T).radial T < 0 ∧ -ε < (R T).h D T ∧ (R T).h D T < 0 := by
  let I := ‖p‖^2+‖q‖^2
  let J := ‖p‖^2*‖q‖^2-⟪p,q⟫^2
  let W := (R 1).valueAt D 1
  let V := D.V p q
  let η := min ε (V/2)
  have hv : 0 < V := A.potential_pos
  have hη : 0 < η := lt_min hε (by positivity)
  have hi : 0 < I := A.psize
  obtain ⟨u,hu,h1,h2,h3⟩ := long_scale (W := W) (B := I+I^3/J) hv hη hL
  let T := u^3*2
  have hp := one_pos.trans hu
  have ht1 : 1 < T := by
    unfold T; linarith only [one_lt_pow₀ hu (by decide : 3 ≠ 0)]
  have ht := one_pos.trans ht1
  have H := A.valid T ht
  have he : T = u^3*(2*1) := by simp [T]
  have hl : -η < (R T).h D T := by
    have h := (H.duration_estimates (A.valid 1 one_pos) hp he).2.1
    rw [A.size ht] at h
    apply lt_of_mul_lt_mul_right _ ht.le
    change 4*u*W < 3*η*T at h1
    change I/(2*T)-4*u*W/3 ≤ _ at h
    linarith only [h,h1,show 0 < I/(2*T) by positivity]
  have hd : (R T).radial T < 0 := by
    by_contra! hg
    have h := H.speed_bound hg
    rw [A.size ht,A.gram ht] at h
    have he' : (R T).energy2 T < V :=
      lt_of_mul_lt_mul_left (h.trans_lt h2) (sq_nonneg T)
    rw [A.ready ht] at hl
    change -η < _ - V at hl
    linarith only [he',hl,show η ≤ V/2 from min_le_right _ _]
  refine ⟨T,h3,hd,lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hl,?_⟩
  have h := H.spent_nonneg (right_mem_Icc.mpr ht.le)
  unfold Path.spent at h
  apply lt_of_mul_lt_mul_right _ ht.le
  linarith only [h,hd]

end Schedule

end ThreeBody
