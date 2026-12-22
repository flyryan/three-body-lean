import ExitMotionStart

/-! A matching state identifies the entire translated forward ray. -/
namespace Three.ExitMotion
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {d s₀ : ℝ} {J : Set ℝ} {y : ℝ→State}


lemma shifted (c : m.Motion I z) (i : t+s∈I) :
    HasDerivAt (fun t=>z (t+s)) (m.drift (z (t+s))) t := by
  simpa only [one_smul,Function.comp_def] using
    (c.dif _ i).scomp t ((hasDerivAt_id' t).add_const s)

theorem continue_ray (c : m.Motion I z) (h : ∀ t:ℝ,0≤t→t+s∈I)
    (a : m.Motion J y) (b : ∀ t:ℝ,0≤t→t∈J) (l : z s=y 0) :
    ∀ t:ℝ,0≤t→z (t+s)=y t := by
  let r (t:ℝ):=z (t+s)
  have prop (u) (hu : u∈Ici (0:ℝ)) : ∀ᶠ w in 𝓝[Ici 0] u, r u=y u ↔ r w=y w := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have dp : HasDerivAt r (m.drift (r u)) u := shifted c (h u hu)
    have dq : HasDerivAt y (m.drift (y u)) u := a.dif _ (b u hu)
    by_cases eq : r u=y u
    · obtain ⟨K,U,hU,lip⟩ := (m.drift_smooth (c.ok _ (h u hu))).exists_lipschitzOnWith
      have e := dp.continuousAt.eventually (show ∀ᶠ x in 𝓝 (r u), x∈U from hU)
      have f := dq.continuousAt.eventually (show ∀ᶠ x in 𝓝 (y u), x∈U from eq ▸
        (show U∈𝓝 (r u) from hU))
      have i : ∀ᶠ w in 𝓝 u,w+s∈I :=
        ((continuousAt_id.add continuousAt_const).eventually (c.op.eventually_mem (h u hu)))
      have j : ∀ᶠ w in 𝓝 u,w∈J:=a.op.mem_nhds (b u hu)
      have k := ODE_solution_unique_of_eventually (v:=fun _=>m.drift) (s:=fun _=>U)
        (Eventually.of_forall fun _=>lip) ((i.mono fun _=>shifted c).and e)
        ((j.mono a.dif).and f) eq
      exact k.mono fun _ d=>iff_of_true eq d
    · have ne := (dp.continuousAt.ne_iff_eventually_ne dq.continuousAt).mp eq
      exact ne.mono fun _ h=>iff_of_false eq h
  intro t ht
  have eq : r 0=y 0 := by simpa only [r,zero_add] using l
  exact ((isPreconnected_Ici.induction₂ (fun u v=> (r u=y u ↔ r v=y v)) prop
    (fun _ _ _ _ _ _ a b=>a.trans b) (fun _ _ _ _ a=>a.symm) (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr ht)).mp eq)

end
end Three.ExitMotion
