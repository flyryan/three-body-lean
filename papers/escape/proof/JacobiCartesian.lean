import JacobiForce

/-! Cartesian field criterion. All coordinates are in an ordered extension
of the reals. Derivations can act on the ambient field. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {φ : Phase →+* E} {h : ℝ} {g : Mix E} {F Z : E → E} {s : E}

theorem Source.newton (o : Source g m h φ F) (a : Area (X g φ) (Y g φ) s)
    (p : ∀ e, 0<φ (rootVar e)) : (read g m h φ s).Newton F :=
  ⟨o.toFits,a,⟨o.law,o.real⟩,o.angular_eq,edges g m h φ s,fun i => p (Mix.edge i),
    o.energy_eq s,(o.accel s).1,(o.accel s).2⟩

lemma different {i j : I} (h : i≠j) : Mix.edge i≠Mix.edge j := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

theorem cartesian (r : Roots E) (o : Fibre.Orbit m h φ F)
    (p : ∀ e, 0<φ (rootVar e)) (t : Fibre.first φ ×₃ Fibre.second φ≠0)
    (v : Dependent (scalar φ) (radius φ))
    (z : Law Z) (w : Fibre.Fixes φ Z) (n : ¬∀ i, Z (φ (velocity i))=0) :
    ∃ e j : Edge, e≠j ∧ opposite m e=opposite m j ∧ φ (rootVar e)=φ (rootVar j) := by
  obtain ⟨g,q⟩ := Mix.factor m (scalar φ)
  obtain ⟨s,a⟩ := root r g t
  have k : Source g m h φ F := ⟨o,q⟩
  obtain ⟨z₁,x,y,u⟩ := k.free z w n
  obtain ⟨i,j,b,c,e⟩ := (k.newton a p).pair r v z₁ x y u
  exact ⟨Mix.edge i,Mix.edge j,different b,c,e⟩

#print axioms cartesian

end
end Three.Jacobi
