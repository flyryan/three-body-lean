import CollinearRay

/-! Writing any choice of two axes as multiples of one direction. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {σ : Edge → ℝ} {k : Link (φ.comp sc) (RingHom.id ℝ)} {J : V ℝ → Prop}


def Row (u : V E) (x : Idx → E) :=
  (∃ a : E, B .x x=a • u) ∧ (∃ b : E, B .y x=b • u)

lemma Row.along {u : V E} {z : Idx → E} (l : Row u z) (t : Edge) :
    Along t (fun _ => u) z := by
  obtain ⟨⟨a,i⟩,⟨b,g⟩⟩ := l
  change (z ∘ Sum.inl)=a • u at i
  change (z ∘ Sum.inr)=b • u at g
  intro j
  cases j <;> cases t <;>
    simp only [Axial.axis,Axial.H,B,sides,Bool.false_eq_true,↓reduceIte,i,g,←add_smul,
      ←sub_smul] <;> exact ⟨_,rfl⟩

lemma Row.area {u : V E} {z : Idx → E} (l : Row u z) :
    B .x z ×₃ B .y z=0 := by
  obtain ⟨⟨a,i⟩,⟨b,g⟩⟩ := l
  rw [i,g,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

lemma Same.row (d : Same φ σ) : Row (Place.unit φ .x) (φ ∘ position) := by
  refine ⟨⟨_,(unnorm _ (Place.radius φ .x)).symm⟩,?_⟩
  have e : φ (rootVar .y) • Place.unit φ .y=B .y (φ ∘ position) := unnorm _ (Place.radius φ .y)
  rw [d,smul_smul] at e
  exact ⟨_,e.symm⟩

lemma Same.multiple (d : Same φ σ) (a : Axes t S) (w : Ruler.At m h ℓ S φ) (j) :
    ∃ b : E, Place.unit φ .x=b • direction φ t j := by
  obtain ⟨f,v⟩ := d.row.along t j
  have l : direction φ t j=f • Place.unit φ .x := (Axial.hom φ t j position).trans v
  have n : f≠0 := by
    intro z
    exact a.nz w j (l.trans (by rw [z,zero_smul]))
  exact ⟨f⁻¹,by rw [l,inv_smul_smul₀ n]⟩

end
end Three.Collinear
