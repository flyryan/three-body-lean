import RigidityFinal

/-! Position changes induced by field derivations. A derivative of velocities is only tangent when a bracket proves it. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}


def Moves (g : ℝ →+* E) (Q V : Idx → E) :=
  ∃ D, Delta g D ∧ D ∘ Q=V

def narrow (m : Data) (g : ℝ →+* E) (Q : Idx → E) :=
  ¬∀ W, Sphere.spin m g Q W=0 → Moves g Q W

lemma plus (x : Delta g D) (y : Delta g F) : Delta g (fun t => D t+F t) :=
  ⟨x.law.plus y.law,fun k => by rw [x.fixed,y.fixed,add_zero]⟩

lemma Moves.add (u : Moves g Q U) (w : Moves g Q W) : Moves g Q (U+W) := by
  obtain ⟨D,d,rfl⟩ := u
  obtain ⟨F,f,rfl⟩ := w
  exact ⟨_,plus d f,rfl⟩

lemma Moves.sub (u : Moves g Q U) (w : Moves g Q W) : Moves g Q (U-W) := by
  obtain ⟨D,d,rfl⟩ := u
  obtain ⟨F,f,rfl⟩ := w
  exact ⟨_,d.sub f,rfl⟩

lemma Moves.scale (u : Moves g Q U) (t : E) : Moves g Q (t • U) := by
  obtain ⟨D,d,rfl⟩ := u
  exact ⟨_,d.scale t,rfl⟩

lemma Moves.cancel (u : Moves g Q (t • U)) (k : t≠0) : Moves g Q U := by
  simpa only [inv_smul_smul₀ k] using u.scale t⁻¹

lemma vec (D F : E → E) (Q : Idx → E) :
    bracket D F ∘ Q=D ∘ (F ∘ Q)-F ∘ (D ∘ Q) := rfl

lemma holds (z : Delta g Z) (l : Z ∘ Q=0) (u : Moves g Q U) :
    Moves g Q (Z ∘ U) := by
  obtain ⟨D,d,rfl⟩ := u
  refine ⟨_,z.br d,?_⟩
  rw [vec,l,show D ∘ (0:Idx → E)=0 from funext fun _ => d.law.zero,sub_zero]

lemma addV (d : Law D) (X Y : Idx → E) :
    D ∘ (X+Y)=D ∘ X+D ∘ Y := funext fun _ => d.add _ _

lemma coeffV (d : Law D) (t : E) (X : Idx → E) :
    D ∘ (t • X)=D t • X+t • (D ∘ X) := funext fun _ => prodD d _ _

lemma zeroV (d : Law D) : D ∘ (0:Idx → E)=0 := funext fun _ => d.zero

lemma liftV (d : Law D) (q : Moves g Q X) (w : Moves g Q Y)
    (u : Moves g Q (D ∘ X)) (v : Moves g Q (D ∘ Y)) (l : U=a • X+b • Y) :
    Moves g Q (D ∘ U) := by
  rw [l,addV d,coeffV d,coeffV d]
  exact ((q.scale _).add (u.scale _)).add ((w.scale _).add (v.scale _))

end
end Three.Dilation
