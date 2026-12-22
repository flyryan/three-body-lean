import DilationFirst

/-! A dilation of positions induces a horizontal variation. The inverse-square homogeneity makes the acceleration tangent. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] [LinearOrder E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}
variable {H : E → E}
namespace Motion
variable (v : Motion m g Q U A F Z)
include v


lemma dilation_spin (d : Delta g D) (e : D ∘ Q=Q) :
    Sphere.spin m g Q (D ∘ U+U)=0 := by
  have t := v.angular D d
  rw [spin_rate m d,e] at t
  rw [spinSum,add_comm,t]

lemma balance [IsStrictOrderedRing E] (d : Delta g D) (e : D ∘ Q=Q) :
    ∃ L, Delta g L ∧ L ∘ Q=D ∘ U+U ∧ L ∘ U= -(F ∘ (D ∘ U)) := by
  refine ⟨_,plus (d.br v.flow) (v.flow.scale 2),?_,?_⟩
  · change bracket D F ∘ Q+(2:E) • (F ∘ Q)=_
    rw [vec,v.q,e,v.q]
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have t := v.dilation d (e.trans (one_smul E Q).symm)
  change bracket D F ∘ U+(2:E) • (F ∘ U)=_
  rw [vec,v.u,t]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma acceleration [IsStrictOrderedRing E] (h : narrow m g Q) (i : Moves g Q Q) :
    Moves g Q A := by
  obtain ⟨D,d,e⟩ := i
  obtain ⟨L,l,s,r⟩ := v.balance d e
  have t := v.transport h ⟨_,d,e⟩ ⟨_,l,s⟩ (v.dilation_spin d e)
  have u : A=bracket L F ∘ Q+(2:E) • (F ∘ (D ∘ U+U)) := by
    rw [vec,v.q,s,r,addV v.flow.law,v.u]
    funext j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [u]
  exact Moves.add ⟨_,l.br v.flow,rfl⟩ (t.scale 2)

end Motion

end
end Three.Dilation
