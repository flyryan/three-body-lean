module

public import ThreeBody.History

/-! # The equal-mass, zero-energy first-alignment statement in labeled disk coordinates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Shapes
open Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {T : ℝ} {e u : E} {f : ℝ → DiskPoint}

lemma curve_cont (H : FirstHit equal T P) : Continuous (curve T P) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases lt_trichotomy t 0 with ht|ht|ht
  · apply (continuousAt_const (y := pole)).congr
    filter_upwards [gt_mem_nhds ht] with s hs
    simp only [curve,ite_eq_left (le_of_lt hs)]
  · subst t
    rw [ContinuousAt,curve_zero]
    have hm : Tendsto (fun u => T*u) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have hc := (continuous_const (y := T)).mul continuous_id
        simpa using! (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos H.time hs
    unfold curve
    apply Tendsto.piecewise (s := Iic (0:ℝ)) tendsto_const_nhds
    rw [compl_Iic]
    apply ((H.shape_limit H.free).comp hm).congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact (ite_eq_left hs.2).symm
  let w (s : ℝ) := T*min s 1
  have hw : Continuous w := by unfold w; fun_prop
  have hm (s : ℝ) (hs : 0 < s) : w s ∈ Ioc 0 T :=
    ⟨mul_pos H.time (lt_min hs one_pos),mul_le_of_le_one_right H.time.le (min_le_right _ _)⟩
  have hc : ContinuousOn P.shape (Ioc 0 T) := by
    have hf : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
    have hx := H.xc.mono hf
    have hy := H.yc.mono hf
    have hne (s : ℝ) (hs : s ∈ Ioc 0 T) : P.I s ≠ 0 := by
      rcases hs.2.eq_or_lt with h|h
      · subst s; exact H.end_positive.ne'
      exact (H.I_pos ⟨hs.1,h⟩).ne'
    exact (((hx.norm.pow 2).div (H.inertia_cont.mono hf) hne).prodMk
      ((hx.inner hy).div (H.inertia_cont.mono hf) hne))
  have hh : ContinuousAt (P.shape ∘ w) t :=
    (hc.comp hw.continuousOn (show MapsTo w (Ioi (0:ℝ)) (Ioc 0 T) from fun s hs => hm s hs))
      |>.continuousAt (lt_mem_nhds ht)
  apply hh.congr
  filter_upwards [lt_mem_nhds ht] with s hs
  simp only [Function.comp_apply,w,curve,ite_eq_right (not_le.mpr hs)]
  split
  · rename_i hs'
    rw [min_eq_left hs'.le]
  · rename_i hs'
    rw [min_eq_right (not_lt.mp hs'),mul_one]

/-- All shapes in the first open hemisphere and the equator are realized.
The common initial equilateral pole is the only shared starting point. -/
structure Conjecture50 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop where
  finite : ∀ {T : ℝ} {P : Path E}, Motion equal T P → Unaligned P T →
    ∀ s ∈ Ioo 0 T, P.shape s ≠ pole →
      ∃ S Q, T ≤ S ∧ FirstHit equal S Q ∧ EqOn Q.state P.state (Ioo 0 T) ∧
        Q.x T = P.x T ∧ Q.y T = P.y T
  geometry : ∀ f, History E f → Continuous f ∧ f 0 = pole ∧ Equator (f 1) ∧
    ∀ t ∈ inside, Interior (f t) ∧ f t ≠ pole
  boundary : ∀ z, Equator z → ∃! f, History E f ∧ f 1 = z
  disjoint : ∀ f g, History E f → History E g →
    ∀ s ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) 1, f s = g t → f = g ∧ s = t
  covering : ∀ z, Interior z → z ≠ pole →
    ∃! w : (ℝ → DiskPoint) × ℝ, History E w.1 ∧ w.2 ∈ inside ∧ w.1 w.2 = z

theorem conjecture50 [ProperSpace E] (B : BasisPair e u) : Conjecture50 E := by
  refine ⟨?_,?_,fun _ hz => unique_alignment B hz,?_,fun _ hz hn => unique_interior B hz hn⟩
  · intro T P H U s hs he
    have hz : P.zeta s < 1 := lt_of_le_of_ne (H.shape_bounds U hs).2.1
      (fun h => he (pole_shape (H.I_pos hs) h))
    obtain ⟨S,Q,ht,_,G,hq,hx,hy⟩ := H.first_hit U hs hz
    exact ⟨S,Q,ht,G,hq,hx,hy⟩
  · intro f F
    refine ⟨?_,F.start.1,F.start.2,fun _ ht => F.open_point ht⟩
    obtain ⟨T,P,H,rfl⟩ := F
    exact curve_cont H
  · exact fun _ _ F G _ hs _ ht he => F.no_crossing G hs ht he

/-- Concrete planar statement with no hypotheses. -/
theorem planar : Conjecture50 (EuclideanSpace ℝ (Fin 2)) := conjecture50 plane_pair

/-- Concrete spatial statement with no hypotheses. -/
theorem spatial : Conjecture50 (EuclideanSpace ℝ (Fin 3)) := by
  have h : Orthonormal ℝ (fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)) :=
    EuclideanSpace.orthonormal_single
  exact conjecture50 (e := EuclideanSpace.single (0 : Fin 3) (1:ℝ))
    (u := EuclideanSpace.single (1 : Fin 3) (1:ℝ))
    ⟨h.1 0,h.1 1,h.2 (by decide : (0 : Fin 3) ≠ 1)⟩

end Shapes

end ThreeBody
