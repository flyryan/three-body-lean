import LineFiberTransfer

/-! All remaining lengths and vector components are determined by the signed Euler ratio. -/
namespace Three.LineFiber
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape LineKepler
variable {E F : Type} [Field E] [Field F] {φ : Phase →+* E} {ψ : Phase →+* F} {c : ℝ →+* F}
  {m : Data} {h t : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}
  {l : Place.Link (scalar φ) c}


def lengthFactor (t : ℝ) : Edge → ℝ
  | .x => 1
  | .y => |t|
  | .z => |1+t|

lemma length (d : Alike m b t) (e : Edge) : dist b.1.pair e=lengthFactor t e*radius b := by
  cases e
  · rw [lengthFactor,one_mul,b.1.dist_x];rfl
  · rw [lengthFactor,b.1.dist_y]
    change len (y b.1.pair) = |t| * len (x b.1.pair)
    rw [d.pos,stretch]
  rw [lengthFactor,b.1.dist_z,other d.pos,stretch];rfl

lemma factor (w : Ruler.At m h ℓ S φ) (d : ∀ z∈S, Alike m z t) (e : Edge) :
    φ (rootVar e)=scalar φ (lengthFactor t e)*φ R := by
  change φ (rootVar e)=φ (sc (lengthFactor t e))*φ R
  rw [←map_mul,←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨z,i,rfl⟩
  rw [map_sub,map_mul,Jacobi.root_value (w.valid z i),read_scalar (w.valid z i),
    read_R (w.valid z i),length (d z i),sub_self]

lemma second (w : Ruler.At m h ℓ S φ) (q : Idx → Phase)
    (u : ∀ z∈S, y (observe (relative z) ∘ q)=t • x (observe (relative z) ∘ q)) (i : Fin 3) :
    φ (q (.inr i))=scalar φ t * φ (q (.inl i)) := by
  change φ (q (.inr i))=φ (sc t) * φ (q (.inl i))
  rw [←map_mul,←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨z,j,rfl⟩
  rw [map_sub,map_mul,read_scalar (w.valid z j)]
  exact sub_eq_zero.mpr (congrFun (u z j) i)

end
end Three.LineFiber
