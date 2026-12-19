import SweepReal

/-! Integrate an arbitrary real derivation of the regular coordinate algebra
on a short real interval. The distance signs are the physical ones. -/
namespace Three.RealPhase.Sway
noncomputable section
open MvPolynomial Filter Topology Set

variable (D : Phase → Phase)
def field (z : State) : State :=
  (fun i => observe z (D (position i)), fun i => observe z (D (velocity i)))

lemma field_smooth {x : State} (a : regular x) : ContDiffAt ℝ 1 (field D) x :=
  (contDiffAt_pi.mpr fun i => smooth_obs a (D (position i))).prodMk
    (contDiffAt_pi.mpr fun i => smooth_obs a (D (velocity i)))

structure Trail (I : Set ℝ) (z : ℝ → State) : Prop where
  op : IsOpen I
  interval : IsPreconnected I
  ok : ∀ t∈I, regular (z t)
  dif : ∀ t∈I, HasDerivAt z (field D (z t)) t

theorem launch {x : State} (a : regular x) :
    ∃ I z, (0:ℝ)∈I ∧ z 0=x ∧ Trail D I z := by
  obtain ⟨z,e,r,hr,d⟩ :=
    (field_smooth D a).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have t : (0:ℝ)∈Ioo (0-r) (0+r) := by simpa using And.intro hr hr
  have ok : ∀ᶠ u in 𝓝 (0:ℝ), regular (z u) :=
    (d 0 t).continuousAt.eventually (open_regular (by rwa [e]))
  have i : ∀ᶠ u in 𝓝 (0:ℝ), u∈Ioo (0-r) (0+r) := isOpen_Ioo.mem_nhds t
  obtain ⟨s,u,h,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (i.and ok)
  exact ⟨Ioo s u,z,h,e,isOpen_Ioo,isPreconnected_Ioo,fun _ hu => (k hu).2,fun t hu => d t (k hu).1⟩

namespace Trail
variable {D} {I : Set ℝ} {z : ℝ → State} {t : ℝ} (c : Trail D I z)
include c
lemma chain (d : Law D) (a : ∀ r, D (sc r)=0) (h : t∈I) (f : Phase) :
    HasDerivAt (fun u => observe (z u) f) (observe (z t) (D f)) t := by
  have ev : ∀ᶠ u in 𝓝 t, Apart (z u).1 :=
    (eventually_mem_set.mpr (c.op.mem_nhds h)).mono c.ok
  let w (p : Phase) := deriv (fun u => observe (z u) p) t
  have g (p) : HasDerivAt (fun u => observe (z u) p) (w p) t :=
    ((smooth_obs (c.ok t h) p).differentiableAt (by norm_num) |>.comp t
      (c.dif _ h).differentiableAt).hasDerivAt
  have e : Rule (observe (z t)) w := by
    constructor <;> intro p q
    · apply (g _).unique
      simp only [map_add]
      exact (g p).add (g q)
    · apply (g _).unique
      simp only [map_mul]
      exact (g p).mul (g q)
  have r : Rule (observe (z t)) (observe (z t) ∘ D) := d.post (observe (z t))
  suffices w f-observe (z t) (D f)=0 by rw [←sub_eq_zero.mp this];exact g _
  apply determined (e.minus r) _ _ _ f
  · intro b
    simp only [Function.comp_apply,a,map_zero,sub_zero]
    exact (g _).unique ((hasDerivAt_const t b).congr_of_eventuallyEq
      (ev.mono fun _ k => by
        simp only [observe,sc,RingHom.comp_apply,sample_eq k,at_C]
        exact value_line k b))
  · intro i
    apply sub_eq_zero.mpr
    have k : HasDerivAt (fun u => (z u).1) (field D (z t)).1 t :=
      (ContinuousLinearMap.fst ℝ Point Point).hasFDerivAt.comp_hasDerivAt t (c.dif _ h)
    exact (g _).unique ((hasDerivAt_pi.mp k i).congr_of_eventuallyEq
      (ev.mono fun _ u => by simp only [observe,position,sample_eq u,at_C,value_Q]))
  · intro i
    apply sub_eq_zero.mpr
    have k : HasDerivAt (fun u => (z u).2) (field D (z t)).2 t :=
      (ContinuousLinearMap.snd ℝ Point Point).hasFDerivAt.comp_hasDerivAt t (c.dif _ h)
    exact (g _).unique ((hasDerivAt_pi.mp k i).congr_of_eventuallyEq
      (ev.mono fun _ u => by simp only [observe,velocity,sample_eq u,at_X]))
end Trail
end
end Three.RealPhase.Sway
