module

public import ThreeBody.TrackBounds

/-! # Existence of an exact zero-energy limit at a prescribed nonzero endpoint -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Euler ι} {P : Path E} {δ k T : ℝ}


variable {Q : ℕ → Path E} {d τ : ℕ → ℝ} {p q : E}

lemma Track.time_bound (H : Track δ T P) (hδ : 0 ≤ δ)
    {B : ℝ} (hb : δ + P.I 1 ≤ B) : T ≤ Real.sqrt (32*(Real.sqrt B)^3) := by
  obtain ⟨t,ht,hu⟩ := H.fan.sample (a := 1/4) (b := 3/4) (by norm_num)
    (by norm_num) (by norm_num)
  have hi : t ∈ inside := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let i : Fin 3 := 2
  have hs : equal.weight δ (T^2) (P.x t) (P.y t) i ≤
      (equal.matrix δ (T^2) (P.x t) (P.y t)).a := by
    apply Finset.single_le_sum (f := equal.weight δ (T^2) (P.x t) (P.y t)) _ (Finset.mem_univ i)
    intro j _
    have hp := equal.pos j
    unfold Euler.weight
    positivity
  have hw : equal.weight δ (T^2) (P.x t) (P.y t) i ≤ 16 := by linarith only [hu,hs]
  have hr := (H.flow t hi).safe i
  have hc : equal.c i = 1/2 := by norm_num [i,equal,Euler.symmetric]
  rw [Euler.weight,hc,div_le_iff₀ (pow_pos (Real.sqrt_pos.mpr hr) 3)] at hw
  have hq : equal.distSq δ (P.x t) (P.y t) i ≤ B := by
    have hzero : equal.z i = 0 := by norm_num [i,equal,Euler.symmetric]
    rw [Euler.distSq,Euler.sep,hzero,zero_smul,add_zero]
    apply le_trans _ hb
    exact add_le_add le_rfl ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (H.size_mono hδ (Ioo_subset_Icc_self hi) right hi.2.le))
  apply Real.le_sqrt_of_sq_le
  linarith only [hw,pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hq) 3]

structure LimitArc (T : ℝ) (P : Path E) : Prop where
  time : 0 < T
  x0 : P.x 0 = 0
  y0 : P.y 0 = 0
  xc : ContinuousOn P.x unit
  yc : ContinuousOn P.y unit
  flow : ∀ t ∈ inside, Dynamics equal 0 (T^2) P t
  zero : ∀ t ∈ inside, P.energy2 t = 2*(T^2 * equal.soft 0 (P.x t) (P.y t))
  spread : Spread P.x P.y
  still : ∀ t ∈ inside, ∀ u z, spin P u z t = 0

lemma LimitArc.track (H : LimitArc T P) (hu : Unaligned P 1) : Track 0 T P :=
  ⟨H.time,H.x0,H.y0,H.xc,H.yc,H.flow,H.zero,hu,H.still⟩

lemma Convergence.zero (H : Convergence D k P Q) {l : ℕ → ℝ}
    (hz : ∀ n, ∀ t ∈ inside, (Q n).energy2 t =
        2*(l n * D.soft (d n) ((Q n).x t) ((Q n).y t)))
    (hd : Tendsto d atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 k)) {t : ℝ} (ht : t ∈ inside) :
    P.energy2 t = 2*(k * D.soft 0 (P.x t) (P.y t)) := by
  have hs := soft_limit (H.reg ht) hd (H.x t (Ioo_subset_Icc_self ht))
    (H.y t (Ioo_subset_Icc_self ht))
  exact tendsto_nhds_unique (((H.v t ht).norm.pow 2).add ((H.w t ht).norm.pow 2))
    (((hl.mul hs).const_mul 2).congr' (Eventually.of_forall fun n => (hz n t ht).symm))

theorem cluster [ProperSpace E] (H : ∀ n, Track (d n) (τ n) (Q n))
    (hd : ∀ n, 0 ≤ d n) (hd' : Tendsto d atTop (𝓝 0))
    (hx : Tendsto (fun n => (Q n).x 1) atTop (𝓝 p))
    (hy : Tendsto (fun n => (Q n).y 1) atTop (𝓝 q)) (hp : 0 < ‖p‖^2+‖q‖^2) :
    ∃ T P, LimitArc T P ∧ P.x 1 = p ∧ P.y 1 = q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (τ ∘ φ) atTop (𝓝 T) ∧
        Convergence equal (T^2) P (Q ∘ φ) := by
  obtain ⟨B,hB⟩ := (hd'.add ((hx.norm.pow 2).add (hy.norm.pow 2))).bddAbove_range
  have hh (n : ℕ) : d n + (Q n).I 1 ≤ B := hB (mem_range_self n)
  have hI (n : ℕ) : (Q n).I 1 ≤ B := (le_add_of_nonneg_left (hd n)).trans (hh n)
  let M := 4*B+1
  have hm : 0 < M := by
    have h : 0 ≤ (Q 0).I 1 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    unfold M
    linarith only [h,hI 0]
  have hb (n : ℕ) : BoundedArc M (Q n) :=
    (H n).control (hd n) (by unfold M; linarith only [hI n])
  have ht (n : ℕ) : τ n ∈ Icc 0 (Real.sqrt (32*(Real.sqrt B)^3)) :=
    ⟨(H n).time.le,(H n).time_bound (hd n) (hh n)⟩
  obtain ⟨φ,hφ,T,hT,X,Y,hl,hX,hY⟩ := select_curves hb hm ht
  have hx0 := hX.start (fun n => (H (φ n)).x0)
  have hy0 := hY.start (fun n => (H (φ n)).y0)
  have he := tendsto_nhds_unique (hX.point _ right) (hx.comp hφ.tendsto_atTop)
  have hf := tendsto_nhds_unique (hY.point _ right) (hy.comp hφ.tendsto_atTop)
  have hfans (n : ℕ) := (H (φ n)).fan
  have hz (n : ℕ) := (H (φ n)).zero
  have hpos := positive_duration hfans hz hX hY hx0 hy0 (by rw [he,hf]; exact hp) hl hT.1
  have hc := newton_limit hfans (fun n => hd (φ n)) hm.le
    (fun n => (hb (φ n)).mx) (fun n => (hb (φ n)).my) hX.point hY.point hX.joint hY.joint
    (hd'.comp hφ.tendsto_atTop) (hl.pow 2) (sq_pos_of_pos hpos)
  exact ⟨T,liftPath X Y,⟨hpos,hx0,hy0,hX.cont.continuousOn,hY.cont.continuousOn,hc.flow,
    fun _ ht => hc.zero hz (hd'.comp hφ.tendsto_atTop) (hl.pow 2) ht,hc.spread,hc.still⟩,
    he,hf,φ,hφ,hl,hc⟩

theorem exact_open [ProperSpace E] (hp : independent p q) :
    ∃ T P, Track 0 T P ∧ P.x 1 = p ∧ P.y 1 = q := by
  obtain ⟨d,_,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose τ Q H hx hy using fun n => soft_arc (hd n) hp
  obtain ⟨T,P,ha,he,hf,_⟩ := cluster H (fun n => (hd n).le) hd'
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hx n).symm))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hy n).symm)) hp.size
  have hr : Unaligned P 1 := ha.spread.end_rank ha.xc ha.yc (by rw [he,hf]; exact hp)
  exact ⟨T,P,ha.track hr,he,hf⟩

end Variational

end ThreeBody
