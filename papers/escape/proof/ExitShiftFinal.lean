import ExitShiftThird

/-! No polynomial in time and the three translates can vanish. -/
namespace Three.ExitShift
noncomputable section
open MvPolynomial ExitPlane ExitLift ExitRank ExitRate ExitPartial
variable {E : Type} [Field E] {s x y z : E} {D W : E → E} {k : ℝ →+* E}
  {U V Z : Edge → E} {a b c : Edge → ℝ} {f : Form}


theorem free (l : Clock k D s) (w : variation D s W)
    (a : ∀ i,rigid D s (U i)) (b : ∀ i,rigid D s (V i))
    (q : vol U V (W ∘ Z)≠0) (h : vanishes k s Z U V f) : f=0 := by
  apply ExitPartial.trivial (vanishes k s Z U V) _ _ f h
  · intro c r
    have y:=r 0 0
    rw [const] at y
    exact (map_eq_zero_iff k k.injective).mp y
  intro p g
  exact stable l w a b q g

theorem conic (l : Clock k D s) (q : ∃ W,variation D s W ∧
    vol (tangent k s a b) (curve k s a b c) (W ∘ Z)≠0)
    (h : vanishes k s Z (tangent k s a b) (curve k s a b c) f) : f=0 := by
  obtain ⟨W,r,m⟩:=q
  exact free l r (fun i=>(fixed l a b c i).2) (fun i=>(fixed l a b c i).1) m h

end
end Three.ExitShift
