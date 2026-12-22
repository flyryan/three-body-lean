/-!
## Comparing futures in physical time

Cycle the labels so that the pair under consideration always has labels 2 and 3.
The inertia, potential and total internal energy are unchanged by this operation.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tail
open Tidal.LongRange Tidal.Ejection Sundman

structure Run where
  M : Masses
  e : ℝ
  D : Set ℝ
  f : ℝ → Triple3
  laws : Flight M e D f
  full : Ici 0 ⊆ D

namespace Run
variable (x : Run) {t : ℝ}

def rot : Run := ⟨Cycle.masses x.M,x.e,x.D,Tidal.Ejection.Cycle.next x.f,Cycle.flight x.laws,x.full⟩
def p := inertiaAt x.M x.f
def q (t : ℝ) := Real.sqrt (x.p t)
def U (t : ℝ) := x.M.binding (x.f t)
def J (t : ℝ) := deriv x.p t/2
def r (t : ℝ) := ‖rightGap (x.f t)‖
def frame := Binary.frame x.M x.e x.f 0

lemma law (ht : 0 ≤ t) : Physical x.M x.e x.f t := x.laws.laws t (x.full ht)
lemma pos (ht : 0 ≤ t) : 0 < x.p t := (x.law ht).apart
lemma qpos (ht : 0 ≤ t) : 0 < x.q t := Real.sqrt_pos.mpr (x.pos ht)
lemma qsq (ht : 0 ≤ t) : x.q t ^ 2 = x.p t := Real.sq_sqrt (x.pos ht).le
lemma cont (ht : 0 ≤ t) : ContinuousAt x.r t :=
  ((x.law ht).cont.snd.snd.sub (x.law ht).cont.snd.fst).norm
lemma nonneg (t) : 0 ≤ x.r t := norm_nonneg _

lemma same : x.rot.p = x.p := funext fun s => Cycle.spread x.M (x.f s)
lemma scalar : x.rot.q = x.q := by unfold q; rw [same]
lemma energy : x.rot.U = x.U := by
  funext t
  have h := Cycle.energy x.M (x.f t) (x.f t)
  unfold Masses.energyOf at h
  rw [Cycle.spread] at h
  exact (sub_right_inj.mp h)

lemma weight : Sundman.weight x.rot.M = Sundman.weight x.M := by
  change Sundman.weight (Cycle.masses x.M) = _
  simp only [Sundman.weight,Cycle.total]
  unfold Cycle.masses
  ring

lemma proper (ht : 0 ≤ t) : ∀ᶠ s in 𝓝[>] t, rightGap (x.f s) ≠ 0 := by
  by_cases e : rightGap (x.f t) = 0
  · obtain ⟨_,d,hd,h⟩ := (x.law ht).second (sub_eq_zero.mp e).symm
    have hn : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
    filter_upwards [(h.eventually (isOpen_ne.mem_nhds hn)).filter_mono (nhdsGT_le_nhdsNE t)]
      with s hs
    intro hz
    apply hs
    change unitEdge (rightGap (x.f s)) = 0
    simp [unitEdge,hz]
  exact (((x.law ht).cont.snd.snd.sub (x.law ht).cont.snd.fst).eventually_ne e).filter_mono
    nhdsWithin_le_nhds

lemma lawsAt (ht : 0 ≤ t) :
    HasDerivAt x.p (2*x.J t) t ∧ ContinuousAt x.J t ∧ ∀ᶠ s in 𝓝[>] t, ordinary (x.f s) := by
  have g := (Binary.observe x.laws (x.full ht) (C := 1-2*x.e) (by linarith)).1
  refine ⟨?_,?_,?_⟩
  · rw [J,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact g.smooth.self_of_nhds.hasDerivAt
  · have hc : ContinuousAt (fun s => (1-2*x.e)*s) t := continuousAt_const.mul continuousAt_id
    convert! g.cont.self_of_nhds.sub hc using 1
    funext s
    exact (add_sub_cancel_right (x.J s) _).symm
  filter_upwards [x.proper ht,x.rot.proper ht,x.rot.rot.proper ht] with s h i j
  exact (ordinary_edges _).mpr ⟨j,h,i⟩

lemma frameI : x.frame.I = x.p := Binary.frame_I
lemma force : x.U t = x.frame.μ*x.frame.k*(x.frame.r t)⁻¹ + x.frame.U t := Binary.potential

lemma regular (ht : 0 ≤ t) (h : ordinary (x.f t)) : x.frame.Ordinary t :=
  Binary.regular x.laws (x.full ht) h

lemma rate (ht : 0 ≤ t) (h : ordinary (x.f t)) : x.J t = x.frame.J t := by
  rw [J,←frameI,(x.regular ht h).dI.deriv,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma accel (ht : 0 < t) (h : ordinary (x.f t)) : HasDerivAt x.J (2*x.e+x.U t) t := by
  rw [force,←add_assoc]
  apply (x.regular ht.le h).dJ.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht,ordinary_near (x.law ht.le).cont h] with s hs h'
  exact x.rate (le_of_lt hs) h'

end Run
end ThreeBody.Space.Tail
end
end
