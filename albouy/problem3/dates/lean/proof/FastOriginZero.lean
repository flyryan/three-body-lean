import FastCatalogFinal

/-! A determining orbit works at all but countably many origins. The proof of countability uses finite-order uniqueness for a polynomial flow. -/
namespace Three.FastOrigin
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}
/-- Every zero of a nontrivial expression on a connected ordinary arc has
finite order. At its last zero derivative the root is simple. -/
theorem simple_cover {A : Type} [CommRing A] [IsNoetherianRing A] {D : A → A}
    {z : ℝ → A →+* ℝ} {f : A}
    (a : JetPath.follows D I z) (o : IsOpen I) (b : IsPreconnected I)
    (r : ¬∀ t ∈ I, z t f = 0) :
    {t ∈ I | z t f = 0}.Countable := by
  classical
  let U := fun k : ℕ => {t ∈ I | z t (D^[k] f) = 0 ∧ z t (D (D^[k] f)) ≠ 0}
  have count (k) : (U k).Countable := by
    have h : IsDiscrete (U k) := by
      apply isDiscrete_iff_nhdsNE.mpr
      intro t l
      have p := (a t l.1 (D^[k] f)).eventually_ne (c:=0) l.2.2
      apply inf_principal_eq_bot.mpr
      exact p.mono fun u e j => e j.2.1
    let := isDiscrete_iff_discreteTopology.mp h
    exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  apply Set.Countable.mono _ (Set.countable_iUnion count)
  intro t l
  by_contra j
  apply r
  apply (JetPath.flat_iff a o b l.1).mp
  intro k
  induction k with
  | zero => exact l.2
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_contra e
    exact j (mem_iUnion.mpr ⟨k,l.1,ih,e⟩)


theorem sparse {f : Phase} (a : m.CartesianMotion I p v)
    (g : f ∉ equationsOf (Trace.arc I p v)) :
    {t ∈ I | observe (relative (p t,v t)) f = 0}.Countable := by
  let := phase_noetherian
  apply simple_cover (D:=m.derivative) (z:=fun t => observe (relative (p t,v t)))
    (fun _ h _ => a.project.chain h _) a.op a.interval
  exact fun l => g (Trace.on_arc.mpr l)

theorem except (H : Region m S) (u : m.Persists S) (j : Room S)
    (a : m.CartesianMotion I p v) (q : ∀ t ∈ I, (p t,v t) ∈ S)
    (r : equationsOf (Trace.arc I p v) = equationsOf S)
    (w : ∀ i, c i ≠ 0) (e : Function.Injective c) :
    {t ∈ I | ¬ Complete m S c (p t,v t)}.Countable := by
  obtain ⟨A,W,D⟩ := FastSeed.generic H u j c w e
  apply Set.Countable.mono _ (Set.countable_iUnion (fun i => sparse (f:=A i) a (by
    rw [r]
    exact W i)))
  intro t b
  by_contra d
  exact b.2 (D _ (q _ b.1) (fun i g => d (mem_iUnion.mpr ⟨i,b.1,g⟩)))

end
end Three.FastOrigin
