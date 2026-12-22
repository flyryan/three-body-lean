import CirclePromote

/-! Reading tangents of the three side lengths from any relation on ordinary positions. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


lemma distance_rate [CharZero E] (φ : Phase →+* E) (d : Law D) (i : Edge) :
    rates (φ ∘ position) (D ∘ (φ ∘ position)) (Jacobi.index i)=
      φ (rootVar i)*D (φ (rootVar i)) := by
  have p : φ ∘ edgeP i=B i (φ ∘ position) := by
    rw [←position_edge]
    exact Axial.hom φ i false position
  have e : (φ (rootVar i))^2=B i (φ ∘ position) ⋆₃ B i (φ ∘ position) := by
    rw [sq,←map_mul,root_square,map_dot,p]
  have t := congrArg D e
  rw [Umbilic.two d,dif_sq d,Stretch.diffB d,mul_assoc] at t
  rw [entry]
  exact (mul_left_cancel₀ two_ne_zero t).symm

lemma restricted_rates [CharZero E] (w : Ruler.At m h ℓ S φ) (t : Shape.lengths S) :
    constrained (φ.comp sc) (φ ∘ position) := by
  have i := Jacobi.limited (Jacobi.lengths w.valid w.kernel t)
  rintro _ _ _ ⟨F,f,rfl⟩ ⟨D,d,rfl⟩ ⟨Z,z,rfl⟩
  have k := i F D Z f d z
  have a (T : E → E) (g : Law T) (j : Fin 3) :
      rates (φ ∘ position) (T ∘ (φ ∘ position)) j=
        Jacobi.radius φ j*(T ∘ Jacobi.radius φ) j := by
    fin_cases j
    · exact distance_rate φ g .x
    · exact distance_rate φ g .y
    exact distance_rate φ g .z
  have u := a F f.law
  have b := a D d.law
  have c := a Z z.law
  simp [dot3,cross,u,b,c] at k ⊢
  linear_combination (Jacobi.radius φ 0*Jacobi.radius φ 1*Jacobi.radius φ 2)*k

end
end Three.Circle
