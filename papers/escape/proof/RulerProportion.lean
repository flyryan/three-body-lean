import RulerRatio

/-! A common directed-gap ratio for positions, velocities and accelerations at each individual member. The ratio may still depend on the member at this stage. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


structure Alike (m : Data) (r : Snapshot) (t : ℝ) : Prop where
  pos : y r.1.pair=t • x r.1.pair
  vel : y r.2.pair=t • x r.2.pair
  acc : y (m.acceleration r.1).pair=t • x (m.acceleration r.1).pair

theorem At.alike [LinearOrder E] [IsStrictOrderedRing E] (w : At m h ℓ S φ)
    (s : Straight S) (p : m.Persists S) (l : ℓ≠0) (i : r∈S) :
    Alike m r (ratio r.1.pair) := by
  have a := w.point ⟨r,i⟩
  obtain ⟨t,g⟩ := Symmetry.Gram.Coordinates.proportional (w.straight s) (Umbilic.pos a).ne'
  have u := w.rotate s p l g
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

theorem alike (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (l : ℓ≠0) (a : Straight S) :
    ∀ r∈S, Alike m r (ratio r.1.pair) := by
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : At m h ℓ S (germAt U) := ⟨s,k⟩
  exact fun _ => w.alike a u l

end
end Three.Ruler
