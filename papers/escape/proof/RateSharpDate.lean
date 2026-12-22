import RateWitnessFinal

/-! Once a rigid instant is attained the velocity is forced there, even in a larger preserved algebraic family on the level. -/
namespace Three.RateSharp
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateRigid RateShoot RateDate ExitPlane RateWitness
variable {m : Data} {q v b : Point} {a E s : ℝ} {I : Set ℝ} {p w : ℝ → Triple} {ℓ : V ℝ} {S : Set Snapshot}


def uniqueAt (s : ℝ) (I : Set ℝ) (p w : ℝ → Triple) (S : Set Snapshot) :=
  dates I p S={s} ∧ {u : Triple | (p s,u)∈S}={w s} ∧
    ∀ t∈I,t≠s → Oval.Full S (p t)

theorem at_turn (c : m.CartesianMotion I p w) (i : s∈I) (j : ∀ᶠ t in atTop,t∈I)
    (h : Scalene b) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (y : instant (p s) (w s)) (k : S ⊆ m.shell E ℓ)
    (o : m.Persists S) (e : m.algebraicOnEnergy E S) (r : (p s,w s)∈S) :
    ℓ≠0 ∧ uniqueAt s I p w S := by
  obtain ⟨H,D,C⟩:=observed c i j h l k o e r
  obtain ⟨_,u,v⟩:=(H s i).resolve_right fun b=>b.1 y
  have z : s∈dates I p S:=D.symm ▸ show s∈{t | t∈I ∧ instant (p t) (w t)} from ⟨i,y⟩
  refine ⟨u,Set.Subset.antisymm (fun t g=>C g z) (Set.singleton_subset_iff.mpr z),v,?_⟩
  intro t g f
  exact ((H t g).resolve_left fun a=>f (C (D.symm ▸ ⟨g,a.1⟩) z)).2

end
end Three.RateSharp
