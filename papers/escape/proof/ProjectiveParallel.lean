import ProjectiveShears

/-! When angular momentum stays in the plane, both the area and its derivative are perpendicular to it. -/
namespace Three.Projective
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial


lemma obstruction (s : S ⊆ m.shell h ℓ) (v : m.Persists S)
    (n : ∀ r∈S, area r ⋆₃ ℓ=0) : Tilt.obstruction m ℓ∈equationsOf S := by
  have e : (sc ∘ ℓ) ⋆₃ normalXY∈equationsOf S := by
    rintro _ ⟨r,j,rfl⟩
    rw [map_dot,read_area (s j).1,
      show observe (relative r) ∘ (sc ∘ ℓ)=ℓ from funext fun _ => read_scalar (s j).1 _,
      dot_comm,n r j]
  have d := invariant_set (m:=m) (fun _ k => (s k).1) v _ e
  rw [dif_dot m.law,m.dvec,zero_dot,zero_add] at d
  intro z k
  rw [Tilt.obstruction,double_cross,sub_dot,mul_dot,mul_dot,dot_comm normalXY (sc ∘ ℓ),
    map_sub,map_mul,map_mul,d z k,e z k,mul_zero,zero_mul,sub_zero]

lemma multiplied (a b c t : ℝ) (l x y : V ℝ) :
    Tilt.K a b c l (t • x) (t • y)=t^4*Tilt.K a b c l x y := by
  simp only [Tilt.K,sub_dot,mul_dot,dot_add,dot_mul]
  ring

lemma parallel (s : S ⊆ m.shell h ℓ) (v : m.Persists S)
    (n : ∀ r∈S, area r ⋆₃ ℓ=0) : Tilt.test m ℓ∈cone S := by
  intro r j t
  have h := (s j).1
  have e := obstruction s v n _ (Set.mem_image_of_mem relative j)
  have a := (read_angular h).trans (s j).2.2
  have b := Tilt.geometric m ℓ h a
  dsimp only at b
  rw [b,neg_eq_zero,(Tilt.read_pair h).1,(Tilt.read_pair h).2] at e
  have k (x y : V ℝ) : t • pack x y=pack (t • x) (t • y) := by
    funext i
    cases i <;> rfl
  rw [pair_eq,k,Tilt.read_test,multiplied,e,mul_zero]

end
end Three.Projective
