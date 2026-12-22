import DilationRigidity

/-! Identify the three force parameters in the original physical phase ring, including signs and total masses. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


def factors (m : Data) (φ : Phase →+* E) (i : Edge) :=
  (φ.comp sc) m.G/(φ (rootVar i))^3

lemma force_piece (φ : Phase →+* E) {u v : Edge → ℝ}
    (l : ∀ i, u i*m.coupling i=m.G*v i) (i) :
    φ ∘ m.forcePart u i=((φ.comp sc) (v i)*factors m φ i) • B i (φ ∘ position) := by
  rw [Data.forcePart,smap,map_mul,Fibre.weight]
  have z : φ ∘ edgeP i=B i (φ ∘ position) := by
    rw [←position_edge]
    exact Axial.hom φ i false position
  rw [z]
  congr 1
  change (φ.comp sc) (u i)*((φ.comp sc) (m.coupling i)/(φ (rootVar i))^3)=_
  rw [←mul_div_assoc,←map_mul,l,map_mul,factors]
  ring

lemma force_sum (φ : Phase →+* E) {u v : Edge → ℝ}
    (l : ∀ i, u i*m.coupling i=m.G*v i) :
    φ ∘ m.total u=
    -(((φ.comp sc) (v .x)*factors m φ .x) • Ruler.x (φ ∘ position)+
      ((φ.comp sc) (v .y)*factors m φ .y) • Ruler.y (φ ∘ position)+
      ((φ.comp sc) (v .z)*factors m φ .z) •
        (Ruler.x (φ ∘ position)+Ruler.y (φ ∘ position))) := by
  have j (x : V Phase) : φ ∘ (-x)= -(φ ∘ x) := funext fun _ => map_neg _ _
  rw [Data.total,j,map_addv,map_addv,force_piece φ l,force_piece φ l,force_piece φ l]
  rfl

end
end Three.Dilation
