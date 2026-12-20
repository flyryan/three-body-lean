import ProjectiveTransfer

/-! Projective freedom of horizontal displacements integrates to arbitrary changes of both columns. -/
namespace Three.Projective
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial


theorem complete (w : Ruler.At m h ℓ S φ)
    (u : ∀ W, Sphere.spin m (φ.comp sc) (φ ∘ position) W=0 →
      ∃ a : E, Moves (φ.comp sc) (φ ∘ position) (W-a • (φ ∘ position))) :
    Restriction.All (cone S) := by
  let g := φ.comp sc
  have p {a b c d : ℝ} (t : Sphere.skew m (RingHom.id ℝ) a b c d=0) :
      Restriction.Holds (cone S) a b c d := by
    have l : Sphere.spin m g (φ ∘ position)
        (mix (φ ∘ position) (g a) (g b) (g c) (g d))=0 := by
      rw [momentum,skew_map,t,map_zero,zero_smul]
    obtain ⟨_,D,y,k⟩ := u _ l
    exact transfer w y k
  have x := m.h₁.ne'
  have y := m.h₂.ne'
  have z := m.h₃.ne'
  have e : α m*γ m-β m*β m≠0 := by
    rw [show α m*γ m-β m*β m=m.det by unfold α γ β Data.det;ring]
    exact m.det_pos.ne'
  apply Restriction.Holds.complete _ _ _ (inv_pos.mpr m.h₂).ne' e
  all_goals apply p
  all_goals simp only [Sphere.skew,RingHom.id_apply,α,γ]
  all_goals field_simp
  all_goals ring


theorem all (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (b : ¬m.isosceles S) : Restriction.All (cone S) := by
  obtain ⟨U,k,y⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,k⟩
  have t (i) : 0<germAt U (rootVar i) := y _ (Jacobi.pos_root w.valid i)
  obtain ⟨F,Z,j⟩ := actual w v n a t
  apply complete w
  intro X e
  by_cases d : Moves ((germAt U).comp sc) (germAt U ∘ position) (germAt U ∘ position)
  · refine ⟨0,?_⟩
    rw [zero_smul,sub_zero]
    by_contra l
    exact b (lift_symmetry w v (j.symmetric (fun u => l (u X e)) d
      (read_newton w n t) (matrix_force m _)))
  obtain ⟨t,i⟩ := _root_.Three.Circle.modulo_radial j d e
  exact ⟨t,i.1⟩

end
end Three.Projective
