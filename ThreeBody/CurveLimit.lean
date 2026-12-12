module

public import ThreeBody.Duration

/-! # Choosing a convergent subsequence of paths including both endpoints -/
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


variable {M R : ℝ} {Q : ℕ → Path E} {τ : ℕ → ℝ}

structure BoundedArc (M : ℝ) (P : Path E) : Prop where
  x0 : P.x 0 = 0
  y0 : P.y 0 = 0
  xc : ContinuousOn P.x unit
  yc : ContinuousOn P.y unit
  mx : Modulus M P.x
  my : Modulus M P.y

omit [InnerProductSpace ℝ E] in
lemma Modulus.control {x : ℝ → E} (H : Modulus M x) (hx : ContinuousOn x unit)
    (hm : 0 < M) (hx0 : x 0 = 0) : stop x hx ∈ family E M := by
  have bound {a b : ℝ} (ha : a ∈ unit) (hb : b ∈ unit) (hle : a ≤ b) :
      dist (x a) (x b)^2 ≤ M*dist a b := by
    rw [dist_comm,dist_eq_norm,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)]
    exact H _ ha _ hb hle
  constructor
  · intro t
    have ht := clip_mem t
    have h := H 0 left _ ht ht.1
    rw [hx0,sub_zero,sub_zero] at h
    exact h.trans (mul_le_of_le_one_right hm.le ht.2)
  intro a b
  change dist (x (clip a)) (x (clip b))^2 ≤ M * dist a b
  apply le_trans _ (mul_le_mul_of_nonneg_left (clip_lip a b) hm.le)
  rcases le_total (clip a) (clip b) with h|h
  · exact bound (clip_mem _) (clip_mem _) h
  · rw [dist_comm,dist_comm (clip a)]
    exact bound (clip_mem _) (clip_mem _) h

structure Approach (x : ℕ → ℝ → E) (X : ℝ → E) : Prop where
  cont : Continuous X
  point : ∀ t ∈ unit, Tendsto (fun n => x n t) atTop (𝓝 (X t))
  joint : ∀ t ∈ inside, Joint x t (X t)

omit [InnerProductSpace ℝ E] in
lemma stop_limit {x : ℕ → ℝ → E} {X : C(ℝ,E)} (hx : ∀ n, ContinuousOn (x n) unit)
    (hl : Tendsto (fun n => stop (x n) (hx n)) atTop (𝓝 X)) : Approach x X := by
  refine ⟨X.continuous,?_,?_⟩
  · intro t ht
    exact (hl.eval (tendsto_const_nhds (x := t))).congr'
      (Eventually.of_forall fun n => stop_eq _ ht)
  intro t ht
  apply ((hl.comp tendsto_fst).eval (tendsto_snd (g := 𝓝 t))).congr'
  filter_upwards [tendsto_snd.eventually (Icc_mem_nhds ht.1 ht.2)] with p hp
  exact stop_eq (hx p.1) hp

omit [InnerProductSpace ℝ E] in
theorem select_curves [ProperSpace E] (H : ∀ n, BoundedArc M (Q n)) (hm : 0 < M)
    (hu : ∀ n, τ n ∈ Icc 0 R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ T ∈ Icc 0 R, ∃ X Y : ℝ → E,
      Tendsto (τ ∘ φ) atTop (𝓝 T) ∧
      Approach (fun n => (Q (φ n)).x) X ∧ Approach (fun n => (Q (φ n)).y) Y := by
  let Z (n : ℕ) := ((stop (Q n).x (H n).xc,stop (Q n).y (H n).yc),τ n)
  have hc := family_compact (E := E) hm
  have hh (n : ℕ) : Z n ∈ (family E M ×ˢ family E M) ×ˢ Icc 0 R :=
    ⟨⟨(H n).mx.control (H n).xc hm (H n).x0, (H n).my.control (H n).yc hm (H n).y0⟩,hu n⟩
  obtain ⟨z,hz,φ,hφ,hz'⟩ := ((hc.prod hc).prod isCompact_Icc).tendsto_subseq hh
  exact ⟨φ,hφ,z.2,hz.2,z.1.1,z.1.2,hz'.snd_nhds,
    stop_limit (fun n => (H (φ n)).xc) hz'.fst_nhds.fst_nhds,stop_limit (fun n => (H (φ n)).yc) hz'.fst_nhds.snd_nhds⟩

omit [InnerProductSpace ℝ E] in
lemma Approach.start {x : ℕ → ℝ → E} {X : ℝ → E} (H : Approach x X) (h : ∀ n, x n 0 = 0) :
    X 0 = 0 :=
  tendsto_nhds_unique (H.point 0 left)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h n).symm))

omit [InnerProductSpace ℝ E] in
lemma constant_curve {X : ℝ → E} (hx : Continuous X) (hz : X 0 = 0)
    (h : ∀ a ∈ inside, ∀ b ∈ inside, a < b → X a = X b) : X 1 = 0 := by
  apply end_eq (f := X) (g := fun _ => (0:E)) zero_lt_one hx.continuousOn continuousOn_const
  intro b hb
  rw [← hz]
  apply tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[>] (0:ℝ)))
  apply hx.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [Ioo_mem_nhdsGT hb.1] with a ha
  exact h a ⟨ha.1,ha.2.trans hb.2⟩ b hb ha.2

lemma positive_duration {d : ℕ → ℝ} {X Y : ℝ → E}
    (H : ∀ n, Fan D (d n) (τ n ^ 2) 1 (Q n))
    (hz : ∀ n, ∀ t ∈ inside, (Q n).energy2 t =
        2*(τ n ^ 2 * D.soft (d n) ((Q n).x t) ((Q n).y t)))
    (hx : Approach (fun n => (Q n).x) X) (hy : Approach (fun n => (Q n).y) Y)
    (hx0 : X 0 = 0) (hy0 : Y 0 = 0) (hp : 0 < ‖X 1‖^2+‖Y 1‖^2)
    (hl : Tendsto τ atTop (𝓝 T)) (ht : 0 ≤ T) : 0 < T := by
  rcases ht.eq_or_lt with h|h
  · subst T
    have he : Tendsto (fun n => τ n ^ 2) atTop (𝓝 0) := by simpa using hl.pow 2
    have hh {a b : ℝ} (ha : a ∈ inside) (hb : b ∈ inside) (hab : a < b) :=
      limit_same H hz hx.point hy.point he ha hb hab
    have hu := constant_curve hx.cont hx0 (fun _ ha _ hb hab => (hh ha hb hab).1)
    have hv := constant_curve hy.cont hy0 (fun _ ha _ hb hab => (hh ha hb hab).2)
    simp [hu,hv] at hp
  exact h

end Variational

end ThreeBody
