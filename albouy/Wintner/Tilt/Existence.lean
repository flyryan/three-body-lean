module

public import Tilt.Answer

/-! The hypotheses are nonvacuous. Any initial triple of distinct
positions and any three velocities admit a local Newtonian motion. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set Filter Topology
open scoped Matrix

theorem open_apart {q : ℝ → Q ℝ} {u : ℝ} (h : Apart (q u)) (c : ContinuousAt q u) :
    ∀ᶠ t in 𝓝 u, Apart (q t) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases n : i=j
  · exact Eventually.of_forall fun _ e => (e n).elim
  have g := ((continuousAt_pi.mp c i).ne_iff_eventually_ne (continuousAt_pi.mp c j)).mp (h i j n)
  exact g.mono fun _ e _ => e

theorem System.launch (M : System) (x y : Q ℝ) (hx : Apart x) (hn : plane x ≠ 0) :
    ∃ I q v, (0:ℝ) ∈ I ∧ Physical M I q v ∧ q 0 = x ∧ v 0 = y ∧
      ∀ t ∈ I, plane (q t) ≠ 0 := by
  obtain ⟨z,hz,a,ha,d⟩ :=
    (M.law (x:=(x,y)) hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let q := fun t => (z t).1
  let v := fun t => (z t).2
  have eq : q 0 = x := congrArg Prod.fst hz
  have vel : v 0 = y := congrArg Prod.snd hz
  let J := Ioo (0-a) (0+a)
  have h : (0:ℝ) ∈ J := ⟨by linarith,by linarith⟩
  have cq : ContinuousAt q 0 := (d 0 h).continuousAt.fst
  have u := open_apart (q:=q) (u:=0) (eq.symm ▸ hx) cq
  have np : plane (q 0) ≠ 0 := eq.symm ▸ hn
  have m : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ J ∧ Apart (q t) ∧ plane (q t) ≠ 0 :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h)).and (u.and ((cont_plane cq).eventually_ne np))
  obtain ⟨r,s,mem,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp m
  refine ⟨Ioo r s,q,v,mem,⟨isOpen_Ioo,isPreconnected_Ioo,fun _ e => (g e).2.1,?_,?_⟩,
    eq,vel,fun _ e => (g e).2.2⟩
  · intro t e
    exact (ContinuousLinearMap.fst ℝ (Q ℝ) (Q ℝ)).hasFDerivAt.comp_hasDerivAt t (d _ (g e).1)
  · intro t e
    exact (ContinuousLinearMap.snd ℝ (Q ℝ) (Q ℝ)).hasFDerivAt.comp_hasDerivAt t (d _ (g e).1)

end Tilt
