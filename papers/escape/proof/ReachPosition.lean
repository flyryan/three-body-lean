import SphereFinal

/-! The vanishing ideal of positions with their three positive lengths and reciprocals. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


open MvPolynomial

def baseMap : domain →+* Phase := MvPolynomial.C

def lifted (S : Set Snapshot) : Ideal domain := (equationsOf S).comap baseMap

def above (S : Set Snapshot) (r : Snapshot) :=
  lifted S ≤ RingHom.ker ((observe (relative r)).comp baseMap)

lemma comparison : lifted S ≤ lifted C ↔ ∀ r∈C, above S r := by
  constructor
  · exact fun a r i _ j => a j _ (Set.mem_image_of_mem relative i)
  rintro a f j _ ⟨x,i,rfl⟩
  exact a x i j

lemma forget (r : Snapshot) (t : domain) :
    observe (relative r) (baseMap t)=pick r.1.pair t := eval₂Hom_C _ _ _

lemma real (s : Place.positions C ⊆ Place.positions S) :
    lifted S ≤ lifted C := by
  rw [comparison]
  intro r i
  obtain ⟨w,l⟩ := present s i
  intro f z
  have v : observe (relative (r.1,w)) (baseMap f)=0 :=
    z _ (Set.mem_image_of_mem relative l)
  rw [RingHom.mem_ker,RingHom.comp_apply,forget]
  rw [forget] at v
  exact v

lemma share (d : Ruler.At m h ℓ S φ) (k : above S r) :
    RingHom.ker (φ.comp baseMap) ≤ RingHom.ker ((observe (relative r)).comp baseMap) := by
  intro p j
  apply k
  change baseMap p∈equationsOf S
  rw [←d.kernel]
  exact j

end
end Three.Reach
