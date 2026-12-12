module

public import ThreeBody.EndpointSpeeds

/-! # Stability of the unique fixed-duration launch -/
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


namespace Flight
variable {τ : ℕ → ℝ}

lemma controlled (H : Flight D 1 P) (hm : 2*(P.I 1+D.V (P.x 1) (P.y 1)) ≤ M) :
    BoundedArc M P := by
  have hb : 2*P.spent D 1 1 ≤ M := by
    have h := H.radial_bound
    rw [div_one] at h
    have hh : 0 ≤ P.energy2 1 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    unfold Path.spent Path.h
    linarith only [hm,hh,h]
  have hl (a : ℝ) (ha : a ∈ unit) (b : ℝ) (hh : b ∈ unit) (hab : a ≤ b) :
      ‖P.x b-P.x a‖^2+‖P.y b-P.y a‖^2 ≤ M*(b-a) := by
    rcases hab.eq_or_lt with he|he
    · subst b; simp
    have hz : 2*(P.spent D 1 b-P.spent D 1 a) ≤ M := by
      linarith only [hb,H.monotone hh right hh.2,H.spent_nonneg ha]
    linarith only [H.chord ha.1 hh.2 he,mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hab)]
  exact ⟨H.x0,H.y0,H.xc,H.yc,
    fun a ha b hh hab => (le_add_of_nonneg_right (sq_nonneg _)).trans (hl _ ha _ hh hab),
    fun a ha b hh hab => (le_add_of_nonneg_left (sq_nonneg _)).trans (hl _ ha _ hh hab)⟩

theorem unit_limit [ProperSpace E] (H : ∀ n, Flight D 1 (Z n)) (G : Flight D 1 P)
    (hx : Tendsto (fun n => (Z n).x 1) atTop (𝓝 (P.x 1)))
    (hy : Tendsto (fun n => (Z n).y 1) atTop (𝓝 (P.y 1))) :
    Tendsto (fun n => ((Z n).v 1,(Z n).w 1)) atTop (𝓝 (P.v 1,P.w 1)) := by
  have hv := soft_limit G.end_reg (tendsto_const_nhds (x := 0)) hx hy
  simp only [Euler.soft_zero] at hv
  obtain ⟨M,hM⟩ := ((((hx.norm.pow 2).add (hy.norm.pow 2)).add hv).const_mul 2).bddAbove_range
  have hb (n : ℕ) : 2*((Z n).I 1+D.V ((Z n).x 1) ((Z n).y 1)) ≤ M :=
    hM (mem_range_self n)
  have hm : 0 < M := lt_of_lt_of_le
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg
      (show 0 < (Z 0).I 1 from independent.size (H 0).end_rank) (D.V_nonnegative _ _))) (hb 0)
  have B (n : ℕ) := (H n).controlled (hb n)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨Q,F,he,hf,φ,_,C⟩ := select (Z := Z ∘ ns) (δ := fun _ => 0)
    (fun n => (H (ns n)).fan) (fun n => B (ns n)) hm (fun _ => le_rfl)
    tendsto_const_nhds (hx.comp hns) (hy.comp hns) G.end_rank
  obtain ⟨ha,hb'⟩ := G.velocity_unique F he hf
  refine ⟨φ,?_⟩
  rw [← ha,← hb']
  exact trace_limit (fun n => H (ns (φ n))) (fun n => B (ns (φ n))) F C

def unitScale (t : ℝ) := (1/t) ^ (1/3:ℝ)

lemma normalize (ht : 0 < T) : 0 < unitScale T ∧ 1 = unitScale T ^ 3*T := by
  unfold unitScale
  refine ⟨by positivity,?_⟩
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num
  field_simp

lemma unitScale_cont (ht : 0 < T) : ContinuousAt unitScale T := by
  have hh : ContinuousAt (fun s : ℝ => 1/s) T :=
    continuousAt_const.div continuousAt_id ht.ne'
  exact hh.rpow_const (Or.inl (by exact (one_div_pos.mpr ht).ne'))

lemma recover {u : ℝ} (hu : 0 < u) (he : 1 = u^3*T) :
    u • (P.longer u).v 1 = P.v T ∧ u • (P.longer u).w 1 = P.w T := by
  have hb : (u^3)⁻¹*1 = T := by rw [he]; field_simp
  have hs : u*(u^2*T) = 1 := by linarith only [he]
  simp [Path.longer,Path.stretch,Path.reframe,smul_smul,hs,
    show (u^3)⁻¹ = T by simpa using hb]

theorem launch_limit [ProperSpace E] (H : ∀ n, Flight D (τ n) (Z n)) (G : Flight D T P)
    (ht : Tendsto τ atTop (𝓝 T))
    (hx : Tendsto (fun n => (Z n).x (τ n)) atTop (𝓝 (P.x T)))
    (hy : Tendsto (fun n => (Z n).y (τ n)) atTop (𝓝 (P.y T))) :
    Tendsto (fun n => ((Z n).v (τ n),(Z n).w (τ n))) atTop (𝓝 (P.v T,P.w T)) := by
  have ht' := (unitScale_cont G.time).tendsto.comp ht
  have hm := normalize G.time
  have hn (n : ℕ) := normalize (H n).time
  have F := G.longer hm.1 hm.2
  have A (n : ℕ) := (H n).longer (hn n).1 (hn n).2
  have hh := unit_limit (fun n => (A n).1) F.1
    (by rw [F.2.1]; exact ((ht'.pow 2).smul hx).congr' (Eventually.of_forall fun n => (A n).2.1.symm))
    (by rw [F.2.2.1]; exact ((ht'.pow 2).smul hy).congr' (Eventually.of_forall fun n => (A n).2.2.1.symm))
  have h := (ht'.smul hh.fst_nhds).prodMk_nhds (ht'.smul hh.snd_nhds)
  rw [(recover (P := P) hm.1 hm.2).1,(recover (P := P) hm.1 hm.2).2] at h
  apply h.congr'
  exact Eventually.of_forall fun n => Prod.ext
    (recover (P := Z n) (hn n).1 (hn n).2).1 (recover (P := Z n) (hn n).1 (hn n).2).2

end Flight

end ThreeBody
