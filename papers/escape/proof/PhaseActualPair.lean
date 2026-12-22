import PhaseActualSpin

/-! One axis has nonzero angular vector. The inputs are actual Cartesian identities. -/
namespace Three.PhaseActual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial IsoSample 
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


variable [LinearOrder E] [IsStrictOrderedRing E]

theorem realize [CharZero E] (roots : Umbilic.Roots E)
    (w : Ruler.At m h ℓ S φ) (a : Match m t S) (n : ∃ r∈S,area r≠0)
    (o : Flow m φ F) (j : ℓ≠0) (q : ¬IsoSample.Equal S)
    (l : ∀ e,0<φ (rootVar e)) :
    PhaseScale.Pair (scalar φ) m.G (twin m t) (apex m t) F
      (pos φ t false) (pos φ t true) (rate φ t false) (rate φ t true)
      (base φ t) (side φ t) := by
  have z : IsoCartesian.sameSide φ t:=(other_side w a).symm
  have g:=IsoCartesian.branch roots o.law o.flow z
  have ne : base φ t≠side φ t := by
    intro e
    have b := (IsoCartesian.read w.valid w.kernel t (Axial.left t)).mp e
    exact q (fun r i=>all_lengths t (b r i) (a.dist r i))
  have y:=four (g.resolve_left ne).2
  have b:=acceleration w a o false
  have d:=acceleration w a o true
  rw [IsoSample.projected,ite_eq_right (by decide : ¬false=true)] at b
  rw [IsoSample.projected,ite_eq_left rfl] at d
  refine ⟨o.law,o.real,m.hG,Axial.positive m (Axial.left t),Axial.positive m t,
    l _,l _,nonzero w n t true,IsoSample.size φ t,height_square w a,o.step t false,o.step t true,b,d,?_⟩
  obtain ⟨r,i,_⟩:=n
  rcases y.one_line with b|c
  · exact .inr ⟨b,fun c=>j (both w a ⟨r,i⟩ b c)⟩
  exact .inl ⟨fun b=>j (both w a ⟨r,i⟩ b c),c⟩

end
end Three.PhaseActual
