import LineShapeRatio

/-! A single real Euler ratio for the entire zero-energy family -/
namespace Three.LineShape
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Ruler Axial
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {ℓ : V ℝ}


lemma alike (w : Ruler.At m h ℓ S φ) {t : E}
    (g : y (φ ∘ position) = t • x (φ ∘ position))
    (u : y (φ ∘ velocity) = t • x (φ ∘ velocity)) [LinearOrder E] [IsStrictOrderedRing E]
    (p : m.Persists S) (i : r∈S) : Alike m r (ratio r.1.pair) := by
  have a := w.point ⟨r,i⟩
  obtain ⟨F,f,c⟩ := w.flow p
  have v : F ∘ φ ∘ position=φ ∘ velocity := by
    funext j
    change F (φ (position j))=φ (velocity j)
    rw [c,position,m.Dq];rfl
  have b : F ∘ φ ∘ velocity=φ ∘ (m.derivative ∘ velocity) :=
    funext fun _ => c _
  have q := carry a f v b g u
  have y₁ := w.transfer i (f:=position) (clear g g)
  have y₂ := w.transfer i (f:=velocity) (clear g u)
  have y₃ := w.transfer i (f:=m.derivative ∘ velocity) (clear g q)
  rw [read_q (w.valid r i)] at y₁
  rw [read_v (w.valid r i)] at y₂
  rw [read_a (w.valid r i)] at y₃
  exact ⟨y₁,y₂,y₃⟩

theorem common (s : S ⊆ m.shell 0 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : Straight S) (v : algebraicRates S) :
    ∃ t, central m t ∧ ∀ r∈S, Alike m r t := by
  obtain ⟨U,k,b⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m 0 0 S (germAt U) := ⟨s,k⟩
  obtain ⟨F,g,f,σ,d,l⟩ := LineAxis.forced w (fun j => b _ (Jacobi.pos_root w.valid j)) u a v
  obtain ⟨t,q,r⟩ := ratio_at d l
  have y (c) (i : c∈S) := alike w q r u i
  obtain ⟨z,j,e⟩ := choose_one (central_finite m) (Tilt.pos_prime s p) test
    (fun c i => ⟨_,(y _ i).central (s i).1,(criterion (s i).1 _).mpr rfl⟩)
  refine ⟨z,j,fun c i => ?_⟩
  rw [←(criterion (s i).1 _).mp (e c i)]
  exact y c i

end
end Three.LineShape
