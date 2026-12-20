import LineFiberHull

/-! A single ordinary arc has exactly the polynomial identities of the Kepler states. -/
namespace Three.LineFiber
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape LineKepler
variable {E F : Type} [Field E] [Field F] {φ : Phase →+* E} {ψ : Phase →+* F} {c : ℝ →+* F}
  {m : Data} {h t : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {l : Place.Link (scalar φ) c}


theorem states (a : m.Valid r) (g : Alike m r t) :
    hull m r={z | Same m t r z} := Set.ext fun _ => full a g

theorem ordinary {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}
    (a : m.CartesianMotion I p v) (j : s∈I) (g : Alike m (p s,v s) t) :
    let K := {z | Same m t (p s,v s) z}
    hull m (p s,v s)=K ∧ arc I p v ⊆ K ∧
      cartEquations (arc I p v)=cartEquations K ∧
      equationsOf (arc I p v)=equationsOf K := by
  have u := valid a _ (holds j)
  dsimp only
  rw [←states u g,exact_ideal a j,equations u]
  exact ⟨rfl,contains_arc a j,(same_equations a j).1,rfl⟩

end
end Three.LineFiber
