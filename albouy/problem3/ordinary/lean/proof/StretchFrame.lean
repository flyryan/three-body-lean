import StretchSample

/-! All possible orientation data for a single arc in the middle case. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial
structure FixedAxes (m : Data) (S : Set Snapshot) (t : Edge) (w : Bool → V ℝ) : Prop where
  active : ∀ j, w j≠0
  geometry : (Ruler.Straight S ∧ w false ×₃ w true=0) ∨
    (Match m t S ∧ w false ⋆₃ w true=0)
  locations : pinned t w S
  rates : ∀ r∈S, Along t w r.2.pair
  whole : fills t w S

lemma FixedAxes.exact {w : Bool → V ℝ} (e : FixedAxes m S t w) (q : Point) :
    (∀ f∈positionEquations S, eval q f=0) ↔ ∃ a b, q=spanOf t w a b :=
  locus e.active e.locations e.whole q

lemma FixedAxes.height {w : Bool → V ℝ} (e : FixedAxes m S t w)
    (p : (positionEquations S).IsPrime) : (positionEquations S).height=4 :=
  le_antisymm (upper p e.active e.whole) (lower p e.active e.locations)

lemma FixedAxes.specialize {w : Bool → V ℝ} {T : Set Snapshot}
    (e : FixedAxes m S t w) (i : T⊆S) (u : positionEquations T=positionEquations S) :
    FixedAxes m T t w := by
  refine ⟨e.active,?_,fun _ h => e.locations _ (i h),fun _ h => e.rates _ (i h),
    fun f l => e.whole f (by rwa [←u])⟩
  rcases e.geometry with ⟨s,k⟩|⟨v,k⟩
  · exact Or.inl ⟨fun _ h => s _ (i h),k⟩
  exact Or.inr ⟨⟨v.mass,fun _ l => v.dist _ (i l),fun _ l => v.rate _ (i l)⟩,k⟩

end
end Three.Stretch
