import StretchBasis

/-! Physical time and its commutator with an active vertical change span all independent axial changes at the generic point. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}
  {t : Edge}


theorem Axes.moves [LinearOrder E] [IsStrictOrderedRing E]
    (b : Axes t S) (w : Ruler.At m h 0 S φ) (p : m.Persists S)
    (n : ¬algebraicRates S) : Moves (φ.comp sc) t (φ ∘ position) := by
  obtain ⟨Z,z,l,g⟩ := Jacobi.vertical w.valid w.kernel n
  obtain ⟨F,f,u⟩ := w.flow p
  have d : Delta (φ.comp sc) F := ⟨f,fun a => (u (sc a)).trans (by rw [m.dsc,map_zero])⟩
  have k : Delta (φ.comp sc) Z := ⟨z,((Fibre.fixes_iff z).mp l).1⟩
  have x (i) : F (φ (position i))=φ (velocity i) := by rw [u,position,m.Dq];rfl
  have j (i) : bracket Z F (φ (position i))=Z (φ (velocity i)) := by
    rw [bracket,x,((Fibre.fixes_iff z).mp l).2,f.zero,sub_zero]
  intro v y
  obtain ⟨a,c,e⟩ := b.ready w z l g y
  let G := bracket Z F
  refine ⟨fun r => a*F r+c*G r,⟨(f.scale a).plus ((k.br d).law.scale c),?_⟩,?_⟩
  · intro r
    rw [d.fixed,show G ((φ.comp sc) r)=0 from (k.br d).fixed r,mul_zero,mul_zero,add_zero]
  rw [e]
  funext i
  change a*F (φ (position i))+c*bracket Z F (φ (position i))=_
  rw [x,j]
  rfl

theorem Axes.scales (b : Axes t S) (s : S ⊆ m.shell h 0)
    (p : (cartEquations S).IsPrime) (u : m.Persists S) (n : ¬algebraicRates S) :
    Scales t S := by
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U) := ⟨s,k⟩
  exact Stretch.scales w (b.moves w u n)

end
end Three.Stretch
