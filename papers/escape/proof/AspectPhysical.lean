import AspectNoSheet

/-! For a nonisosceles family at one joint level the position pair (3,8) is impossible. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
open RealPhase.Fibre RealPhase.Data.Frame


theorem exclude (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0)
    (l : ℓ≠0) (b : ¬m.isosceles S) (t : ¬algebraicRates S)
    (d : 3≤(positionEquations S).height)
    (h₁ : ∀ r∈S, inPlane ℓ r) : False := by
  obtain ⟨U,j,k⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,j⟩
  have u (i) : 0<germAt U (rootVar i) := k _ (Jacobi.pos_root w.valid i)
  obtain ⟨_,_,r,_,_,a,_,z,j,i⟩ := Torque.conditions w v n u l b t d h₁
  exact no_form r a z j i

theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (b : ¬m.isosceles S)
    (t : (cartEquations S).height=(positionEquations S).height+5) :
    ℓ≠0 ∧ ¬Shape.lengths S ∧ oneFreeRate S ∧
    ((¬planeRelation S ∧ Projective.cone S=⊥ ∧
      (positionEquations S).height=1 ∧ (cartEquations S).height=6) ∨
    ((∀ r∈S, inPlane ℓ r) ∧ Projective.cone S=NormalMotion.planar ℓ ∧
      (positionEquations S).height=2 ∧ (cartEquations S).height=7)) := by
  obtain ⟨l,h,a,k⟩ := ScaleBound.classify s p u n b t
  refine ⟨l,h,a,k.imp_right ?_⟩
  rintro ⟨e,z,y|⟨d,_⟩⟩
  · exact ⟨e,z,y⟩
  obtain ⟨i,g⟩ := a.1
  exact (exclude s p u n l b (fun c => g (c i)) d.ge e).elim

end
end Three.Aspect
