import PlaneReadSix

/-! A proper exception on a planar level projects into a polynomial equation on the six readings. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


abbrev Coord := Fin 6 → ℝ
abbrev Test := MvPolynomial (Fin 6) ℝ

def lift (m : Data) (h : ℝ) (ℓ : V ℝ) (A : Axes n) (w : Coord) (r : Snapshot) :=
  r ∈ slice m h ℓ n ∧ observe (relative r) area2 ≠ 0 ∧ observe (relative r) radialY ≠ 0 ∧
    readings (flat m A) r = w

theorem triangle {A : Axes n} {w : Coord} (k : lift m h ℓ A w r) : area r ≠ 0 := by
  intro b
  apply k.2.1
  rw [area2,map_dot,read_area k.1.1.1,b,zero_dot]

theorem projected (a : compatible n ℓ) (A : Axes n)
    (v : f ∉ equationsOf (slice m h ℓ n)) :
    ∃ F : Test, F ≠ 0 ∧ ∀ w, eval w F ≠ 0 → ∀ r, lift m h ℓ A w r →
      observe (relative r) f ≠ 0 := by
  let T := {r ∈ slice m h ℓ n | observe (relative r) f = 0}
  have j : T ⊆ slice m h ℓ n := fun _ u => u.1
  have b : f ∈ equationsOf T := by rintro _ ⟨z,u,rfl⟩; exact u.2
  obtain ⟨F,k,y⟩ := six j a b v (ordinary m A)
  refine ⟨F,k,?_⟩
  intro w u r l g
  apply u
  rw [←l.2.2.2]
  exact y _ ⟨l.1,g⟩

end
end Three.PlaneRead
