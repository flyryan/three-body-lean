import LineKeplerFinal

/-! A map on positions, velocities and positive distances preserves every algebraic phase observation. -/
namespace Three.LineFiber
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape LineKepler
variable {E F : Type} [Field E] [Field F] {φ : Phase →+* E} {ψ : Phase →+* F} {c : ℝ →+* F}
  {m : Data} {h t : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {l : Place.Link (scalar φ) c}


def paired (l : Place.Link (scalar φ) c) (ψ : Phase →+* F) : Subring Phase where
  carrier := {z | l.rel (φ z) (ψ z)}
  one_mem' := by simp only [Set.mem_ofPred_eq,map_one];exact l.one
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero];exact l.zero
  add_mem' := by
    intro a b u v
    simp only [Set.mem_ofPred_eq,map_add]
    exact l.plus u v
  mul_mem' := by
    intro a b u v
    simp only [Set.mem_ofPred_eq,map_mul]
    exact l.times u v
  neg_mem' := by
    intro a u
    simp only [Set.mem_ofPred_eq,map_neg]
    exact l.neg u

theorem transfer (a : ∀ r, ψ (sc r)=c r)
    (q : l.vec (φ ∘ position) (ψ ∘ position))
    (u : l.vec (φ ∘ velocity) (ψ ∘ velocity))
    (r : ∀ j, l.rel (φ (rootVar j)) (ψ (rootVar j))) :
    RingHom.ker φ ≤ RingHom.ker ψ := by
  have g : ∀ z, z∈paired l ψ := by
    apply RealPhase.whole
    · intro z
      change l.rel (φ (sc z)) (ψ (sc z))
      rw [a];exact l.const z
    · exact fun i => q i
    · exact fun i => u i
    · exact r
    intro i
    change l.rel (φ (invVar i)) (ψ (invVar i))
    rw [Fibre.inverse,Fibre.inverse]
    exact l.inverse (r i) (Place.radius ψ i)
  intro z e
  exact l.vanish (g z) e

end
end Three.LineFiber
