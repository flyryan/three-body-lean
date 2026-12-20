import LineOrderFinal

/-! The directed first edge of a preserved zero-spin collinear family is fixed in time -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Collinear LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot}


abbrev n (φ : Phase →+* E) : V E := Place.unit φ .x

lemma held [CharZero E] (w : Ruler.At m h 0 S φ) (a : Ruler.Fixed S)
    (o : Fibre.Orbit m h φ F) : F ∘ n φ = 0 := by
  have b : Fibre.first φ ×₃ speed₁ φ = 0 := by
    apply w.cross (X:=Ruler.x position) (Y:=Ruler.x velocity)
    intro r i
    change Ruler.x (observe (relative r) ∘ position) ×₃
      Ruler.x (observe (relative r) ∘ velocity) = 0
    rw [Axial.read_q (w.valid r i),Axial.read_v (w.valid r i)]
    exact (a _ i).2.1
  have l : φ (rootVar .x)*φ (rootVar .x) = Fibre.first φ ⋆₃ Fibre.first φ :=
    Place.base2 φ .x
  have k := Place.radius φ .x
  obtain ⟨c,d⟩ := Symmetry.Gram.Coordinates.proportional b
    (l.symm.trans_ne (mul_ne_zero k k))
  have t := o.first'.trans d
  exact Place.still o.law k (Place.lengthRate o.law k l t) t

structure Frame [LinearOrder E] (m : Data) (h : ℝ) (φ : Phase →+* E) (F : E → E)
    (g : Mix E) (f : Mix ℝ) (σ : Edge → ℝ) : Prop where
  source : Source g m h φ F
  mass : Matched (scalar φ) g f
  sign : Signed σ
  same : Same φ σ
  fixed : F ∘ n φ = 0
  pos : ∀ e, 0 < φ (rootVar e)

end
end Three.LineAxis
