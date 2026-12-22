import TurnBaseOrbit

/-! Descent of independent velocity variation to the given field. -/
namespace Three.TurnBase
noncomputable section
open TurnMotion LineField ZPlane LogPole LinePole IsoConic IsoRatio Polynomial
variable {E L : Type*} [Field E] [Field L] {F W : E → E} {D V : L → L}
  {i : E →+* L} {x y u v d α β γ P Q : E} {z : L} {p : E[X]}


theorem changing [CharZero E] (m : Orbit F x y u v d α β γ P Q)
    (na : α≠0) (nb : β≠0) (ng : γ≠0) (ns : γ-1≠0)
    (axis : P=0 ∨ Q=0) (active : P≠0 ∨ Q≠0)
    (w : area x y u v≠0)
    (dil : ∃ W, Law W ∧ (∀ z, F z=0 → W z=0) ∧ W x=x ∧ W y=y) :
    LineFlex.Flex F x y u v := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨D,g,t⟩:=extend_rule i.injective (m.law.post i)
  have e : ∀ z,D (i z)=i (F z):=t
  obtain ⟨W,f,fix,dx,dy⟩:=dil
  obtain ⟨V,l,r⟩:=extend_rule i.injective (f.post i)
  have b : ∀ z,V (i z)=i (W z):=r
  have q : ∀ z,D z=0 → V z=0:=lift m.law f fix g l e b
  have h₁ : i γ-1≠0:=by rw [←map_one i,←map_sub];exact (map_ne_zero i).mpr ns
  have h₂ : i P=0 ∨ i Q=0:=axis.imp (fun a=>by rw [a,map_zero]) (fun a=>by rw [a,map_zero])
  have h₃ : i P≠0 ∨ i Q≠0:=active.imp (map_ne_zero i).mpr (map_ne_zero i).mpr
  have h₄ : area (i x) (i y) (i u) (i v)≠0:=by
    simpa only [area,map_sub,map_mul] using (map_ne_zero i).mpr w
  apply IsoFlex.descend i e
  exact TurnFlex.closed (push m i g e) ((map_ne_zero i).mpr na)
    ((map_ne_zero i).mpr nb) ((map_ne_zero i).mpr ng) h₁ h₂ h₃ h₄
    ⟨V,l,q,by rw [b,dx],by rw [b,dy]⟩

end
end Three.TurnBase
