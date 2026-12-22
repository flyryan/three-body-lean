/-!
## A classical solution on the real line is a maximal motion

The comparison motion may include binary encounters. Agreement of position
and velocity is open by ordinary uniqueness. It is closed because a limiting
point of agreement is itself an ordinary configuration.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Scatter
open ThreeBody.Release
open ThreeBody.Space.Congruence.Twin (centre)

variable {M : Masses} {P V : Triple3} {q v g : ℝ → Triple3} {t e d : ℝ} {D : Set ℝ}

structure Whole (M : Masses) (q v : ℝ → Triple3) : Prop where
  apart : ∀ t, Sundman.ordinary (q t)
  speed : ∀ t, HasDerivAt q (v t) t
  force : ∀ t, HasDerivAt v (M.accel (q t)) t

lemma center_speed (M : Masses) (h : HasDerivAt q V t) :
    HasDerivAt (fun u => M.center (q u)) (M.center V) t :=
  (centre M).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

lemma spread_velocity (M : Masses) (V : Triple3) :
    M.spread V = M.kinetic V - M.total * ‖M.center V‖^2 := by
  simp only [Masses.spread,Masses.relative,Masses.center,Masses.kinetic,
    ← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_add_right,
    real_inner_smul_right,real_inner_comm]
  have ht := M.total_pos
  field_simp
  unfold Masses.total
  ring

lemma spread_pos (M : Masses) (h : Sundman.ordinary P) : 0 < M.spread P := by
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have ht := M.total_pos
  have ha := h.1
  unfold leftGap at ha
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  positivity

lemma Whole.energy (h : Whole M q v) (t : ℝ) :
    M.energyOf (q t) (v t) = M.energyOf (q 0) (v 0) := by
  have center (s : ℝ) : HasDerivAt (fun u => M.center (v u)) 0 s := by
    have he : M.center (M.accel (q s)) = 0 := by
      unfold Masses.center Masses.accel
      module
    rw [← he]
    exact center_speed M (h.force s)
  have hc := is_const_of_deriv_eq_zero (fun u => (center u).differentiableAt)
    (fun u => (center u).deriv) t 0
  have work (s) := Masses.rest_work (h.speed s) (h.force s) (h.apart s)
  have hw := is_const_of_deriv_eq_zero (fun u => (work u).differentiableAt)
    (fun u => (work u).deriv) t 0
  rw [Masses.energyOf,Masses.energyOf,spread_velocity,spread_velocity,hc]
  linarith only [hw]

lemma Whole.physical (h : Whole M q v) (t : ℝ) :
    Physical M (M.energyOf (q 0) (v 0)) q t := by
  have hd : deriv q = v := funext fun x => (h.speed x).deriv
  have ho := (ordinary_edges _).mp (h.apart t)
  refine ⟨spread_pos M (h.apart t),(h.speed t).continuousAt,
    (center_speed M (h.speed t)).differentiableAt,?_,?_,?_,?_⟩
  · intro _
    rw [hd]
    exact ⟨h.energy t,(h.speed t).differentiableAt,h.force t⟩
  · exact fun e => (ho.1 (sub_eq_zero.mpr e.symm)).elim
  · exact fun e => (ho.2.1 (sub_eq_zero.mpr e.symm)).elim
  · exact fun e => (ho.2.2 (sub_eq_zero.mpr e.symm)).elim

lemma Whole.same_near (h : Whole M q v) (k : Flight M e D g) (ht : t ∈ D)
    (hp : q t = g t) (hv : v t = deriv g t) : q =ᶠ[𝓝 t] g := by
  let x := fun u => (q u,v u)
  let y := fun u => (g u,deriv g u)
  have match_at : x t = y t := Prod.ext hp hv
  have ordinary := (show Sundman.ordinary (g t) from hp ▸ h.apart t)
  have dx (u : ℝ) : HasDerivAt x (field M (x u)) u := (h.speed u).prodMk (h.force u)
  have dy : ∀ᶠ u in 𝓝 t, HasDerivAt y (field M (y u)) u := by
    filter_upwards [k.near ht,Signal.regular_near (k.laws t ht) ordinary] with u hu ho
    obtain ⟨_,hq,ha⟩ := hu.regular ho
    exact hq.hasDerivAt.prodMk ha
  obtain ⟨K,U,hu,hK⟩ := (field_regular (V := v t) M (h.apart t)).exists_lipschitzOnWith
  have hy : U ∈ 𝓝 (y t) := match_at ▸ hu
  have eq : x =ᶠ[𝓝 t] y := ODE_solution_unique_of_eventually
    (v := fun _ => field M) (s := fun _ => U) (Eventually.of_forall fun _ => hK)
    (eventually_of_mem ((dx t).continuousAt hu) fun u i => ⟨dx u,i⟩)
    (dy.and (dy.self_of_nhds.continuousAt hy)) match_at
  exact eq.mono fun _ he => congrArg Prod.fst he

private lemma limiting {u w : ℝ → Triple3} (hu : ContinuousAt u t) (hw : ContinuousAt w t)
    (h : ∃ᶠ s in 𝓝 t, u s = w s) : u t = w t := by
  apply sub_eq_zero.mp
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    (h.mono fun _ he => sub_eq_zero.mpr he) (hu.sub hw)

lemma Whole.agrees (h : Whole M q v) (k : Flight M e D g)
    (hp : q 0 = g 0) (hv : v 0 = deriv g 0) : EqOn q g D := by
  let A := {t | q =ᶠ[𝓝 t] g}
  have ho : IsOpen A := isOpen_iff_mem_nhds.mpr fun t he => eventually_eventually_nhds.mpr he
  have step : closure A ∩ D ⊆ A := by
    rintro t ⟨hc,ht⟩
    have near : ∃ᶠ s in 𝓝 t, q =ᶠ[𝓝 s] g := mem_closure_iff_frequently.mp hc
    have eq := limiting (h.speed t).continuousAt (k.laws t ht).cont
      (near.mono fun _ he => he.self_of_nhds)
    have ha := ((k.laws t ht).regular (eq ▸ h.apart t)).2.2
    exact h.same_near k ht eq (limiting (h.force t).continuousAt ha.continuousAt
      (near.mono fun s he => (h.speed s).deriv.symm.trans he.deriv.self_of_nhds))
  have here : D ⊆ A := k.interval.subset_of_closure_inter_subset ho
    ⟨0,k.origin,h.same_near k k.origin hp hv⟩ step
  exact fun _ ht => (show q =ᶠ[𝓝 _] g from here ht).self_of_nhds

theorem Whole.maximal (h : Whole M q v) : MaximalFlight M (q 0) (v 0) univ q := by
  refine ⟨⟨isOpen_univ,isPreconnected_univ,mem_univ _,fun t _ => h.physical t⟩,rfl,
    h.speed 0,?_,⟨fun k => (not_bddAbove_univ k).elim,fun k => (not_bddBelow_univ k).elim⟩,
    fun _ _ _ => rfl,?_⟩
  · intro a _ b _
    simp [h.apart]
  · intro e D g k hg hv
    exact ⟨subset_univ _,h.agrees k hg.symm hv.deriv.symm⟩

theorem Swift.motion (h : Swift M d P V) :
    ∃ q, MaximalFlight M P V univ q ∧ ∀ t, d*(1+|t|) < gap (q t) := by
  obtain ⟨z,hz,r⟩ := h.whole
  have H : Whole M (fun t => (z t).1) (fun t => (z t).2) :=
    ⟨fun t => (positive _).mp ((mul_pos h.pos (by positivity)).trans (r t).1),
      fun t => (r t).2.fst,fun t => (r t).2.snd⟩
  exact ⟨_,by simpa only [hz] using H.maximal,fun t => (r t).1⟩

end ThreeBody.Space.Sides.Scatter
end
end
