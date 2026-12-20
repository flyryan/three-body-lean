import PlaceRails

/-! Transferring a real family using only positions, positive lengths and two directions. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {p : Bool → V E} {d : Bool → V ℝ}


/-- A transported basis on the two lines of allowed velocities. Only the second
line can collapse to zero at the target, which then forces motion along the base. -/
structure Access (φ : Phase →+* E) (t : Edge) (r : Snapshot)
    (k : Link (φ.comp sc) (RingHom.id ℝ)) (p : Bool → V E) (d : Bool → V ℝ) : Prop where
  positions : k.vec (φ ∘ position) r.1.pair
  lengths : ∀ i, k.rel (φ (rootVar i)) (dist r.1.pair i)
  links : ∀ j, k.vec (p j) (d j)
  sides : ∀ j, ∃ a : E, p j=a • direction φ t j
  held : ∀ Z : E → E, Law Z → Fibre.Fixes φ Z → ∀ j, Z ∘ p j=0
  second : p true≠0
  first : d false≠0
  velocity : Along t d r.2.pair

theorem landing [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h ℓ S φ) (a : Axes t S) (n : ¬algebraicRates S)
    (cl : m.algebraicOnEnergy h S) (s : m.Valid r) (e : m.energy r.1 r.2=h)
    (i : Access φ t r k p d) : r∈S := by
  refine available w a n cl s e (k:=k) i.positions i.lengths
    (k.slide t false (i.links false)) (k.slide t true (i.links true))
    (follows i.sides (railIn t p false)) (follows i.sides (railIn t p true))
    ?_ (railNZ i.first t) (railInd i.second t) (rails i.velocity)
  intro Z z f
  exact ⟨railFixed t z (i.held Z z f) false,railFixed t z (i.held Z z f) true⟩

end
end Three.Place
