import LinePhysicalAxis

/-! Read the same long distance and the same three masses on the whole real family. -/
namespace Three.LinePhysical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic LineOrder LineAxis Jacobi Ruler Axial LineShape
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E}
  {σ : Edge → ℝ} {F : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}
  {i j k : I}


def Ordered (S : Set Snapshot) (i j k : I) : Prop :=
  (∀ b : I → ℝ, Umbilic.total b=b i+b j+b k) ∧
  ∀ r∈S, RealPhase.dist r.1.pair (Mix.edge k) =
    RealPhase.dist r.1.pair (Mix.edge i) + RealPhase.dist r.1.pair (Mix.edge j)

def Tests (m : Data) (S : Set Snapshot) :=
  ∃ i j k, Ordered S i j k ∧
    LineFrames.Compatible (charge m i*charge m k/LineOrdered.product m)
      (charge m i*charge m j/LineOrdered.product m)
      (charge m j*charge m k/LineOrdered.product m)

theorem ordered [LinearOrder E] [IsStrictOrderedRing E] (d : LineAxis.Frame m h φ F g f σ)
    (w : Ruler.At m h 0 S φ) (l : Route f σ E i j k) : Ordered S i j k := by
  constructor
  · intro b
    apply (scalar φ).injective
    simpa only [Umbilic.total,map_add] using l.perm (fun z => scalar φ (b z))
  have e : φ (rootVar (Mix.edge k) - (rootVar (Mix.edge i)+rootVar (Mix.edge j)))=0 := by
    rw [map_sub,map_add]
    change radius φ k - (radius φ i + radius φ j)=0
    rw [←d.distance,←d.distance,←d.distance,l.ordered,LineOrdered.gap_sum,sub_self]
  intro r u
  have a := (w.vanishes _).mp e _ (Set.mem_image_of_mem relative u)
  rw [map_sub,map_add,root_value (w.valid r u),root_value (w.valid r u),
    root_value (w.valid r u)] at a
  exact sub_eq_zero.mp a

end
end Three.LinePhysical
