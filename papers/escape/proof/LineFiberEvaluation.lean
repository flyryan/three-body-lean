import LineFiberColumns

/-! Specialize all the phase variables at a valid state with the same shape. -/
namespace Three.LineFiber
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape LineKepler
variable {E F : Type} [Field E] [Field F] {φ : Phase →+* E} {ψ : Phase →+* F} {c : ℝ →+* F}
  {m : Data} {h t : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {l : Place.Link (scalar φ) c}


theorem accept (w : Ruler.At m h ℓ S φ) (u : ∀ z∈S, Alike m z t)
    (a : m.Valid b) (g : Alike m b t)
    (q : l.vec (φ ∘ X) (c ∘ x b.1.pair)) (v : l.vec (φ ∘ LineKepler.U) (c ∘ x b.2.pair))
    (x₀ : l.rel (φ R) (c (radius b))) :
    RingHom.ker φ ≤ RingHom.ker (observe (relative b)) := by
  have k : RingHom.ker φ ≤ RingHom.ker (c.comp (observe (relative b))) := by
    apply transfer (l:=l)
    · intro y
      rw [RingHom.comp_apply,read_scalar a]
    · change l.vec (φ ∘ position) (c ∘ (observe (relative b) ∘ position))
      rw [read_q a]
      exact columns w _ _ g.pos (fun z i => by rw [read_q (w.valid z i)];exact (u z i).pos) q
    · change l.vec (φ ∘ velocity) (c ∘ (observe (relative b) ∘ velocity))
      rw [read_v a]
      exact columns w _ _ g.vel (fun z i => by rw [read_v (w.valid z i)];exact (u z i).vel) v
    intro e
    rw [factor w u,RingHom.comp_apply c,Jacobi.root_value a,length g,map_mul]
    exact l.times (l.const _) x₀
  intro z d
  exact (map_eq_zero_iff c c.injective).mp (k d)

end
end Three.LineFiber
