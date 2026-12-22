import StretchTransfer

/-! Generic nonzero axes and velocities along them. A vertical change of velocities also preserves the parallelism equations. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}
  {t : Edge}


structure Axes (t : Edge) (S : Set Snapshot) : Prop where
  witness : ∃ r∈S, ∀ j, Axial.axis t j r.1.pair≠0
  held : ∀ r∈S, ∀ j, Axial.axis t j r.1.pair ×₃ Axial.axis t j r.2.pair=0

lemma Axes.nz (b : Axes t S) (w : Ruler.At m h ℓ S φ) (j) :
    φ ∘ Axial.axis t j position≠0 := by
  obtain ⟨r,i,n⟩ := b.witness
  intro k
  apply n j
  rw [←read_q (w.valid r i),←hom]
  funext l
  exact (w.vanishes _).mp (congrFun k l) _ (Set.mem_image_of_mem relative i)

lemma Axes.line (b : Axes t S) (w : Ruler.At m h ℓ S φ) (j) :
    φ ∘ Axial.line t j=0 := by
  funext i
  apply (w.vanishes _).mpr
  rintro _ ⟨r,k,rfl⟩
  exact congrFun ((line_read (w.valid r k) t j).trans (b.held r k j)) i

lemma Axes.ultra {q : Bool → V E} (k : q=fun j => φ ∘ Axial.axis t j position)
    {u : Idx → E} (b : Along t (fun j => Axial.axis t j (φ ∘ position)) u) :
    Along t q u := by
  rw [k]
  intro j
  dsimp only
  rw [hom]
  exact b j

lemma Axes.ready [LinearOrder E] [IsStrictOrderedRing E]
    (b : Axes t S) (w : Ruler.At m h 0 S φ)
    (z : Law Z) (l : Fibre.Fixes φ Z) (g : ¬∀ i, Z (φ (velocity i))=0)
    {u : Idx → E} (y : Along t (fun j => Axial.axis t j (φ ∘ position)) u) :
    ∃ a b : E, u=a • (φ ∘ velocity)+b • ((Z ∘ φ) ∘ velocity) := by
  have v := w.variation z l
  have f := b.line w
  have a := Axial.along (b.nz w) f
  have x := v.along (b.nz w) (fun j => by rw [Function.comp_assoc,f,dif_zero z])
  have r : (Z ∘ φ) ∘ velocity≠0 := fun h => g (congrFun h)
  have j : φ ∘ velocity≠0 := by
    intro e
    apply g
    intro i
    rw [show φ (velocity i)=0 from congrFun e i,z.zero]
  refine Axial.span a x (Axes.ultra rfl y) j ?_
  intro c e
  rw [v.block (kinetic_nz w.level w.kernel z g) e,zero_smul] at e
  exact r e

end
end Three.Stretch
