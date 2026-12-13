module

public import ThreeBody.FlyBoth

/-! # A scalene start with protected tails in both time directions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

lemma seed_access (hd : 0 < d) : access d seed := by
  let R := 10001 + 201/d
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨T,hT,a,b,Y,Q,h,G,h₁,h₂,h₃⟩ := reference R hR
  let z t := axial (a t) (b t) (Y t) (Q t) (h t)
  have hz : z 0 = seed := by
    dsimp only [z]
    rw [G.a0,G.b0,G.Y0,G.Q0,G.h0]
    rfl
  have H : Run z T := by
    intro t ht
    refine ⟨?_,axial_rate G ht⟩
    have he := axial_sep (a t) (b t) (Y t) (Q t) (h t)
    exact ⟨(G.pos _ ht).trans_eq he.1.symm,(G.pos _ ht).trans_eq he.2.symm⟩
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) : near d (z t) := axial_near hd (G.pos _ ht)
  have hy : R < height (z T) := by simpa [height,z,axial,outer,Complex.real_smul] using h₁
  have hh : 10000 < height (z T) := by
    unfold R at hy;linarith only [hy,show 0 < 201/d by positivity]
  have hc : 1/3 < drift (z T) := by simpa [drift,z,axial,speed,Complex.real_smul] using h₂
  rw [← hz]
  refine ⟨T,hT,_,H.route hT.le hn,hh,?_,?_,?_,?_⟩
  · apply lt_trans _ (mul_lt_mul_of_pos_left hy hd)
    rw [show R = 10001+201/d from rfl,mul_add,mul_div_cancel₀ _ hd.ne']
    linarith
  · have he : 60 / height (z T) ≤ 60 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hh.le
    unfold reserve; linarith only [he,hc]
  · rw [show z T = axial _ _ _ _ _ from rfl,axial_length];linarith only [h₃]
  rw [H.energy_eq (right_mem_Icc.mpr hT.le),hz,seed_metrics.1]
  norm_num

def interiorStart (d : ℝ) (p : Phase) :=
  ∀ᶠ q in 𝓝 p, 0 < (root q).re ∧ Ready d 1 q

lemma starts (hd : 0 < d) :
    ∃ p, Constraints p ∧ access d p ∧ access d (mirror p) ∧ interiorStart d p := by
  have ht (t : ℝ) : 0 < (tilt t).1.re := by simp [tilt]
  have hc : ContinuousAt (initial ∘ tilt) 0 := (chart_cont (ht _)).comp tilt_cont.continuousAt
  have hm : ∀ᶠ p in 𝓝 seed, access d (mirror p) :=
    mirrored (by rw [seed_mirror]; exact (seed_access hd).open_at)
  have he : ∀ᶠ p in 𝓝 ((initial ∘ tilt) 0), access d p ∧ access d (mirror p) ∧
      ∀ᶠ q in 𝓝 p, Window d 1 q := by
    rw [Function.comp_apply,tilt_zero]
    exact (seed_access hd).open_at.and
      (hm.and (eventually_eventually_nhds.mpr (seed_window hd zero_lt_one)))
  obtain ⟨t,⟨h₁,h₂,h₃⟩,h₄⟩ :=
    (((hc.eventually he).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hr : Continuous (fun q => (root q).re) := by unfold root;fun_prop
  have hp : 0 < (root (initial (tilt t))).re := ht t
  refine ⟨initial (tilt t),⟨initial_defect (ht _),initial_spin (ht _)⟩,h₁,h₂,?_⟩
  unfold interiorStart
  filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hp),h₃,scalene_near h₄] with q hq hw ha
  exact ⟨hq,hw,ha.1,ha.2⟩

theorem protected_start (hd : 0 < d) :
    ∃ p, Constraints p ∧ project p ∈ avoided ∧ interiorStart d p ∧
      locked d p ∧ locked d (mirror p) := by
  obtain ⟨p,hf,h₁,h₂,hp⟩ := starts hd
  obtain ⟨q,hq,hc,h₃,h₄⟩ := both_ends (P := interiorStart d) hd hf h₁ h₂
    (eventually_eventually_nhds.mpr hp)
  exact clean_nearby hc hq.self_of_nhds.1
    ((eventually_eventually_nhds.mpr hq).and (h₃.open_at.and (mirrored h₄.open_at)))

end ThreeBody.Release.Escape.Lift
