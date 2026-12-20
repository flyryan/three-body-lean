import ApsisMoveReference

/-! First change phase at fixed orientation, then change orientation at a fixed target direction. -/
namespace Three.ApsisMove
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Place Hodograph
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E} {k R : E}
  {N U A H B n v : V E} {l : Place.Link c c}


theorem combined [LinearOrder E] [IsStrictOrderedRing E]
    (a : Hodograph.Motion D k R N U H) (g : H ⋆₃ H≠0)
    (f : ∀ r, D (c r)=0) (u : n ⋆₃ n=1) (j : H ⋆₃ n=0) (y : H ⋆₃ v=0) (h : D ∘ n=0)
    (p : l.rel k k) (q : l.vec H H) (b : l.vec n n)
    (e : l.vec (eccentric k N U H) (eccentric k n v H)) :
    ∃ J : Place.Link c c, J.vec N n ∧ J.vec U v := by
  obtain ⟨d,_,x,z⟩ := land a (reference a g u j h) f
  have r := mapped g q (l.sum e (l.scale p b))
  change l.vec (speed k H (eccentric k N U H) n) (speed k H (eccentric k n v H) n) at r
  rw [returns g y] at r
  exact ⟨d.comp l,fun i => ⟨_,x i,b i⟩,fun i => ⟨_,z i,r i⟩⟩

end
end Three.ApsisMove
