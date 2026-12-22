import WindowRolle

/-! The algebraic iterates are the actual time derivatives. A nonidentity has only isolated zeros. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {m : Data} {I K : Set ℝ} {p v : ℝ → Triple} {s t : ℝ}
  {ι : Type} [Fintype ι] {F : ι → Phase} {n : ℕ} {f : Phase}


open Filter Topology

variable (c : m.CartesianMotion I p v)
include c

lemma actual (j : s∈I) (f : Phase) (n : ℕ) :
    iteratedDeriv n (along p v f) s=jet m.derivative (point p v s) n f := by
  induction n generalizing s with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have q : iteratedDeriv n (along p v f) =ᶠ[𝓝 s] along p v (m.derivative^[n] f) :=
      (eventually_mem_set.mpr (c.op.mem_nhds j)).mono (fun t e => ih e)
    rw [iteratedDeriv_succ]
    have e := ((first c j (m.derivative^[n] f)).congr_of_eventuallyEq q).deriv
    rw [e,jet,Function.iterate_succ_apply']
    rfl

lemma zeros (j : s∈I) (h : near (along p v f) s) (n : ℕ) :
    near (along p v (m.derivative^[n] f)) s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact rolle ih ((eventually_mem_set.mpr (c.op.mem_nhds j)).mono
      (fun _ k => first c k _))

theorem isolated (b : f ∉ equationsOf (arc I p v)) (j : s∈I) :
    ∀ᶠ t in 𝓝 s, t≠s → along p v f t≠0 := by
  by_contra q
  have a : near (along p v f) s :=
    fun w => q (w.mono (fun _ k l r => k ⟨l,r⟩))
  apply b
  rw [exact_ideal c j]
  intro n
  exact at_zero (zeros c j a n) (first c j _).continuousAt

theorem finite (b : f ∉ equationsOf (arc I p v)) (k : IsCompact K) (e : K ⊆ I) :
    {t∈K | along p v f t=0}.Finite := by
  by_contra w
  obtain ⟨s,j,t⟩ := Set.Infinite.exists_accPt_of_subset_isCompact w k (fun _ y => y.1)
  exact (accPt_iff_frequently.mp t) ((isolated c b (e j)).mono
    (fun _ a h => a h.1 h.2.2))

end
end Three.Window
