module

public import ThreeBody.BrakeMap
public import ThreeBody.LaunchReadings

/-! # Starting at the endpoint of a one-sided Newtonian solution -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : ℝ → X}

def tangentStart (f : ℝ → X) (a : X) (t : ℝ) :=
  if t < 0 then t • a + f 0 else f t

lemma tangentStart_eq (f : ℝ → X) (a : X) (ht : 0 ≤ t) : tangentStart f a t = f t :=
  ite_eq_right ht.not_gt

lemma start_deriv (ht : 0 < T)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (hg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)))
    (h : ∀ t ∈ Ioo 0 T, HasDerivAt f (g t) t) : HasDerivAt (tangentStart f (g 0)) (g 0) 0 := by
  have hh := Ioo_mem_nhdsGT ht
  have hr : HasDerivWithinAt f (g 0) (Ici 0) 0 := by
    have hc : ContinuousWithinAt f (Ioi 0) 0 := hf
    refine hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun s hs => (h s hs).differentiableAt.differentiableWithinAt)
      (hc.mono Ioo_subset_Ioi_self) hh ?_
    apply hg.congr'
    filter_upwards [hh] with s hs
    exact (h s hs).deriv.symm
  have hl : HasDerivAt (fun s : ℝ => s • g 0+f 0) (g 0) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (g 0)).add_const (f 0)
  have ha : HasDerivWithinAt (tangentStart f (g 0)) (g 0) (Iic 0) 0 := by
    apply hl.hasDerivWithinAt.congr_of_mem _ self_mem_Iic
    intro u hu
    rcases (show u ≤ 0 from hu).eq_or_lt with e|e
    · subst u
      simp [tangentStart]
    exact ite_eq_left e
  have hb := hr.congr_of_mem (f₁ := tangentStart f (g 0))
    (fun _ hu => tangentStart_eq _ _ hu) self_mem_Ici
  exact (ha.union hb).hasDerivAt (by rw [Iic_union_Ici];exact univ_mem)

lemma tangent_deriv (ht : 0 < T)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (hg : Tendsto g (𝓝[>] 0) (𝓝 (g 0)))
    (h : ∀ u ∈ Ioo 0 T, HasDerivAt f (g u) u) (hu : t ∈ Ico 0 T) :
    HasDerivAt (tangentStart f (g 0)) (g t) t := by
  rcases hu.1.eq_or_lt with e|e
  · subst t; exact start_deriv ht hf hg h
  exact (h _ ⟨e,hu.2⟩).congr_of_eventuallyEq
    (eventually_of_mem (le_mem_nhds e) fun _ ha => tangentStart_eq _ _ ha)

end

/-- A release from rest interpreted with only one-sided data at time
zero gives exactly the same positions and velocities at nonnegative times. -/
theorem from_right (hT : 0 < T) (h₀ : v 0 = 0) (hc : ContinuousOn q (Icc 0 T))
    (hv : Tendsto v (𝓝[>] 0) (𝓝 (v 0))) (hr : ∀ t ∈ Ico 0 T, triangle (q t))
    (hs : ∀ t ∈ Ioo 0 T, HasDerivAt q (v t) t)
    (hn : ∀ t ∈ Ioo 0 T, HasDerivAt v (M.accel (q t)) t) :
    ∃ p w, Contact M T p w ∧ EqOn p q (Ici 0) ∧ EqOn w v (Ici 0) := by
  let p := tangentStart q (v 0)
  let w := tangentStart v (M.accel (q 0))
  have hp : EqOn p q (Ici 0) := fun _ hu => tangentStart_eq _ _ hu
  have hw : EqOn w v (Ici 0) := fun _ hu => tangentStart_eq _ _ hu
  have hq := start_tendsto hT hc
  have ha : Tendsto (fun t => M.accel (q t)) (𝓝[>] 0) (𝓝 (M.accel (q 0))) :=
    (accel_regular M (Sundman.ordinary_triangle M (hr _ (left_mem_Ico.mpr hT)))).continuousAt.tendsto.comp hq
  refine ⟨p,w,⟨hT,(hw self_mem_Ici).trans h₀,hc.congr (fun _ ht => hp ht.1),
    fun u hu => by rw [hp hu.1];exact hr u hu,?_,?_⟩,hp,hw⟩
  · intro u hu
    rw [hw hu.1]
    exact tangent_deriv hT hq hv hs hu
  intro u hu
  rw [hp hu.1]
  exact tangent_deriv hT hv ha hn hu

end ThreeBody.Release
