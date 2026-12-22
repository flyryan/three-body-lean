import FixedEnergyProduct

/-! A prescribed countable collection of observations and the ordinary one-motion conclusion together. -/
namespace Three.FixedEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField KeplerScale Filter Topology
variable {m : Data} {p : State} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


def Complete (m : Data) (p : State) (h d : ℝ) :=
  let r := start m p h d
  m.Valid r ∧ m.energy r.1 r.2 = h ∧
    ScaleFinish.Single m r.1.pair r.2.pair ∧ ScaleFamily.Covers m r

theorem complete (e : ImpulseBridge.Eligible m p) (g : feasible m p h d)
    (l : KeplerScale.Law m (start m p h d) ScaleFinish.once) :
    Complete m p h d := by
  have t := ordinary e g
  have b : ScaleFinish.Single m (start m p h d).1.pair (start m p h d).2.pair :=
    KeplerScale.single t l
  exact ⟨t,hit e g,b,ScaleFamily.covers t b⟩

theorem together {ι : Type} [Countable ι] (r : ι → ℕ) (C : ∀ i, Fin (r i) → ℝ)
    (e : ImpulseBridge.Eligible m p) (a : ∀ i j, 0 < C i j) (o : ∀ i, StrictMono (C i)) :
    ∃ B : Set ℝ, B.Countable ∧ ∀ h d : ℝ, feasible m p h d → h*d ∉ B →
      Complete m p h d ∧ ∀ i, KeplerScale.Law m (start m p h d) (C i) := by
  choose T w l using fun i => product e (a i) (o i)
  obtain ⟨A,f,k⟩ := product e (c:=ScaleFinish.once) (fun _ => one_pos) (fun i j u => by omega)
  refine ⟨A ∪ ⋃ i, T i,f.union (Set.countable_iUnion w),?_⟩
  intro h d g b
  refine ⟨complete e g (k h d g (fun t => b (Or.inl t))),?_⟩
  exact fun i => l i h d g (fun t => b (Or.inr (Set.mem_iUnion.mpr ⟨i,t⟩)))

end
end Three.FixedEnergy
