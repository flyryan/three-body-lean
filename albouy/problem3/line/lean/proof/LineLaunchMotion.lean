import LineLaunchClosed

/-! At every energy, a constant signed ratio on one ordinary arc can be detected at a single instant. -/
namespace Three.LineLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial LineShape LineOrbit Filter Topology
variable {m : Data} {h : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {t : ℝ} {ℓ : V ℝ}


lemma rate {z : ℝ → Triple} {w : Triple} (j : I ∈ 𝓝 s)
    (a : ∀ u∈I, y (z u).pair = t • x (z u).pair) (d : TripleRate z w s) :
    y w.pair=t • x w.pair := by
  funext i
  have e := hasDerivAt_pi.mp d.pair (.inr i)
  have f := (hasDerivAt_pi.mp d.pair (.inl i)).const_mul t
  apply e.unique
  apply f.congr_of_eventuallyEq
  filter_upwards [j] with u h
  exact congrFun (a u h) i

theorem fixed_iff (c : m.CartesianMotion I p v) (j : s∈I) :
    (∀ u∈I, y (p u).pair=t • x (p u).pair) ↔ Alike m (p s,v s) t := by
  constructor
  · intro a
    have w : ∀ u∈I, y (v u).pair=t • x (v u).pair :=
      fun u k => rate (c.op.mem_nhds k) a (c.first u k)
    exact ⟨a s j,w s j,rate (c.op.mem_nhds j) w (c.second s j)⟩
  intro a u k
  exact on_hull (valid c _ (holds j)) a (contains_arc c j (holds k))

theorem arc_iff (c : m.CartesianMotion I p v) (j : s∈I) :
    SingleShape (arc I p v) ↔ ∃ t : ℝ, Alike m (p s,v s) t := by
  constructor
  · rintro ⟨t,g⟩
    exact ⟨t,(fixed_iff c j).mp (fun _ k => g _ (holds k))⟩
  rintro ⟨t,e⟩
  exact ⟨t,fun _ i => on_hull (valid c _ (holds j)) e (contains_arc c j i)⟩

end
end Three.LineLaunch
