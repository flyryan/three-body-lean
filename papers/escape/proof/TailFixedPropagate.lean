import TailActionFinal

/-! A fixed ordinary state stays fixed throughout a connected interval. -/
namespace Three.TailFixed
noncomputable section
open RealPhase Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair ExitPlane TailAction
variable {m : Data} {T : Point →ₗ[ℝ] Point} {v q b : Point} {g s t d : ℝ} {H : Track}
  {I : Set ℝ} {z y : ℝ → State}


theorem same (c : m.Motion I z) (h : m.Motion I y) (i : s∈I) (j : t∈I)
    (a : z s = y s) : z t = y t := by
  have prop (u) (hu : u∈I) : ∀ᶠ w in 𝓝[I] u, z u=y u ↔ z w=y w := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have dp := c.dif u hu
    have dq := h.dif u hu
    by_cases eq : z u=y u
    · obtain ⟨K,U,hU,lip⟩ := (m.drift_smooth (c.ok u hu)).exists_lipschitzOnWith
      have e := dp.continuousAt.eventually (show ∀ᶠ w in 𝓝 (z u), w∈U from hU)
      have f := dq.continuousAt.eventually (show ∀ᶠ w in 𝓝 (y u), w∈U from eq ▸
        (show U∈𝓝 (z u) from hU))
      have r : ∀ᶠ w in 𝓝 u,w∈I := c.op.mem_nhds hu
      have k := ODE_solution_unique_of_eventually (v:=fun _=>m.drift) (s:=fun _=>U)
        (Eventually.of_forall fun _=>lip) ((r.mono c.dif).and e)
        ((r.mono h.dif).and f) eq
      exact k.mono fun _ d=>iff_of_true eq d
    · have ne := (dp.continuousAt.ne_iff_eventually_ne dq.continuousAt).mp eq
      exact ne.mono fun _ w=>iff_of_false eq w
  exact (c.interval.induction₂ (fun u w=> (z u=y u ↔ z w=y w)) prop
    (fun _ _ _ _ _ _ r b=>r.trans b) (fun _ _ _ _ r=>r.symm) i j).mp a

def keeps (T : Point →ₗ[ℝ] Point) (p : State) :=
  T p.1 = p.1 ∧ T p.2 = p.2

theorem propagate (a : TailAction.Good m T) (c : m.Motion I z) (i : s∈I) (j : t∈I)
    (e : keeps T (z s)) : keeps T (z t) := by
  let r := fun t => (T (z t).1,T (z t).2)
  have h : m.Motion I r := by
    refine ⟨c.op,c.interval,fun _ w => a.apart (c.ok _ w),?_⟩
    intro u w
    have k : Apart (z u).1 := c.ok u w
    have d := c.dif u w
    have dre : m.drift (z u) = ((z u).2,m.G • A m (z u).1) :=
      TailFlight.drift m k (z u).2
    rw [dre] at d
    have o : HasDerivAt r (T (z u).2,T (m.G • A m (z u).1)) u :=
      (ExitAngle.read d.fst T).prodMk (ExitAngle.read d.snd T)
    rw [map_smul,a.force] at o
    change HasDerivAt r (m.drift (T (z u).1,T (z u).2)) u
    rw [TailFlight.drift m (a.apart k)]
    exact o
  have w := same h c i j (Prod.ext e.1 e.2)
  exact ⟨congrArg Prod.fst w,congrArg Prod.snd w⟩

end
end Three.TailFixed
