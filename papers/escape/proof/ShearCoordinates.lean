import ShearRegular

/-! A field containing the six position coordinates where the three squared lengths have independent square classes. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot} {φ : Phase →+* E}


open MvPolynomial ZPlane

lemma algebra (φ : Phase →+* E) (B : Subring E) (c : ∀ r, φ (sc r)∈B)
    (p : ∀ i, φ (Xcol i)∈B) (q : ∀ i, φ (Ycol i)∈B) :
    ∀ f : R, φ (embedQ f)∈B := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C t => exact c t
  | add f g h i =>
    rw [map_add,map_add]
    exact B.add_mem h i
  | mul_X f j h =>
    rw [map_mul,map_mul]
    apply B.mul_mem h
    rcases j with i|i
    · exact p i
    exact q i

lemma coordinates [CharZero E] [IsAlgClosed E] (w : Ruler.At m h ℓ S φ)
    (a : Restriction.All (positionEquations S)) (r : ∃ r∈S, area r≠0) :
    ∃ B : Subring E, FieldInside B ∧ (∀ f : R, φ (embedQ f)∈B) ∧
      Seven B (φ (rootVar .x)*φ (rootVar .x)) (φ (rootVar .y)*φ (rootVar .y))
        (φ (rootVar .z)*φ (rootVar .z)) := by
  obtain ⟨D,F,d,f,p,q,x,y,i,j⟩ := motions w a
  obtain ⟨v,u,z⟩ := valid w r
  obtain ⟨l₁,l₂,l₃⟩ := sides φ
  rw [l₁,l₂,l₃]
  refine ⟨common d f,field d f,algebra φ _ ?_ ?_ ?_,seven d f v u z x y i j⟩
  · exact fun h => ⟨(track d).fixed_ratio (p h),(track f).fixed_ratio (q h)⟩
  · exact fun t => ⟨(track d).shift_ratio (u:=φ (Ycol t)) (congrFun x t) (congrFun y t),
      (track f).fixed_ratio (congrFun i t)⟩
  exact fun t => ⟨(track d).fixed_ratio (congrFun y t),
    (track f).shift_ratio (u:=φ (Xcol t)) (congrFun j t) (congrFun i t)⟩

end
end Three.Shear
