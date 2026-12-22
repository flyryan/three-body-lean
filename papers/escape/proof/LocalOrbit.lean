import FiniteFlow
import Mathlib.Analysis.ODE.ExistUnique

/-! Ordinary real dynamics. The arbitrary value of the global evaluation
map at a collision is never used on the open set of regular states. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial Filter Topology Set

abbrev State := Point × Point
def regular (z : State) := Apart z.1
def observe (z : State) := sample z.1 z.2

lemma dist_smooth {x : State} (a : regular x) (e) :
    ContDiffAt ℝ 1 (fun z : State => dist z.1 e) x := by
  have h (i) : ContDiffAt ℝ 1 (fun z : State => edgeAt z.1 e i) x := by
    cases e
    · simp only [at_x];fun_prop
    · simp only [at_y];fun_prop
    · simp only [at_z,Pi.add_apply,at_x,at_y];fun_prop
  have k (i) := (h i).mul (h i)
  have d : ContDiffAt ℝ 1 (fun z : State => edgeAt z.1 e ⋆₃ edgeAt z.1 e) x :=
    ((k 0).add (k 1)).add (k 2)
  have n : edgeAt x.1 e ⋆₃ edgeAt x.1 e≠0 := by
    rw [←square_at,←dist_sq]
    exact mul_ne_zero (a e) (a e)
  exact d.sqrt n

lemma open_regular {x : State} (a : regular x) : ∀ᶠ z in 𝓝 x, regular z := by
  have u e := (dist_smooth a e).continuousAt.eventually_ne (a e)
  exact ((u .x).and ((u .y).and (u .z))).mono fun _ ⟨i,j,k⟩ e => by cases e <;> assumption

def smooth (x : State) : Subring Phase where
  carrier := {p | ContDiffAt ℝ 1 (fun z => observe z p) x}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero];exact contDiffAt_const
  one_mem' := by simp only [Set.mem_ofPred_eq,map_one];exact contDiffAt_const
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq,map_add]
    exact ContDiffAt.add hp hq
  mul_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq,map_mul]
    exact ContDiffAt.mul hp hq
  neg_mem' := by
    intro p hp
    simp only [Set.mem_ofPred_eq,map_neg]
    exact ContDiffAt.neg hp

lemma smooth_obs {x : State} (a : regular x) (p : Phase) :
    ContDiffAt ℝ 1 (fun z => observe z p) x := by
  apply Data.phase_generated (smooth x) _ _ _ _ _ p
  · intro r
    have d : ContDiffAt ℝ 1 (fun _ : State => r) x := contDiffAt_const
    exact d.congr_of_eventuallyEq ((open_regular a).mono fun z h => by
      simp only [observe,sample_eq (show Apart z.1 from h),at_C,value_line])
  · intro i
    have d : ContDiffAt ℝ 1 (fun z : State => z.1 i) x := by fun_prop
    exact d.congr_of_eventuallyEq ((open_regular a).mono fun z h => by
      simp only [observe,sample_eq (show Apart z.1 from h),at_C,value_Q])
  · intro e
    exact (dist_smooth a e).congr_of_eventuallyEq ((open_regular a).mono fun z h => by
      simp only [observe,sample_eq (show Apart z.1 from h),at_C,value_ρ])
  · intro e
    exact ((dist_smooth a e).inv (a e)).congr_of_eventuallyEq ((open_regular a).mono fun z h => by
      simp only [observe,sample_eq (show Apart z.1 from h),at_C,value_inv,Pi.inv_apply])
  · intro i
    have d : ContDiffAt ℝ 1 (fun z : State => z.2 i) x := by fun_prop
    exact d.congr_of_eventuallyEq ((open_regular a).mono fun z h => by
      simp only [observe,sample_eq (show Apart z.1 from h),at_X])

namespace Data
variable (m : Data)

def drift (z : State) : State := (z.2,fun i => observe z (C (m.forceCoord i)))

lemma drift_smooth {x : State} (a : regular x) : ContDiffAt ℝ 1 m.drift x :=
  contDiffAt_snd.prodMk (contDiffAt_pi.mpr fun i => smooth_obs a (C (m.forceCoord i)))

structure Motion (I : Set ℝ) (z : ℝ → State) : Prop where
  op : IsOpen I
  interval : IsPreconnected I
  ok : ∀ t∈I, regular (z t)
  dif : ∀ t∈I, HasDerivAt z (m.drift (z t)) t

theorem launch {x : State} (a : regular x) :
    ∃ I z, (0:ℝ)∈I ∧ z 0=x ∧ m.Motion I z := by
  obtain ⟨z,e,r,hr,d⟩ :=
    (m.drift_smooth a).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have t : (0:ℝ)∈Ioo (0-r) (0+r) := by simpa using And.intro hr hr
  have ok : ∀ᶠ u in 𝓝 (0:ℝ), regular (z u) :=
    (d 0 t).continuousAt.eventually (open_regular (by rwa [e]))
  have i : ∀ᶠ u in 𝓝 (0:ℝ), u∈Ioo (0-r) (0+r) := isOpen_Ioo.mem_nhds t
  obtain ⟨s,u,h,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (i.and ok)
  exact ⟨Ioo s u,z,h,e,isOpen_Ioo,isPreconnected_Ioo,fun _ hu => (k hu).2,fun t hu => d t (k hu).1⟩
end Data
end
end Three.RealPhase
