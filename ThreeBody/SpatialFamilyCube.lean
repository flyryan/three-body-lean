module

public import ThreeBody.SpatialFamilyStart

/-! # Independent real errors in the eighteen coordinates and four physical constants -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

/-- Vary each of the eighteen coordinates independently. -/
structure Data (r : ℝ) (Q V : Triple3) : Prop where
  position : Box9 r Q Seven.initial
  velocity : Box9 r V (Seven.velocities 1)

/-- Vary the three masses and the gravitational constant independently. -/
structure Parameters (r : ℝ) (M : Masses) : Prop where
  a : |M.m₁ - 3| ≤ r
  b : |M.m₂ - 4| ≤ r
  c : |M.m₃ - 5| ≤ r
  gravity : |M.G - 1| ≤ r

lemma Parameters.fixed (hr : 0 ≤ r) : Parameters r Seven.masses := by
  constructor <;> simp [Seven.masses,hr]

lemma Data.central (hr : 0 ≤ r) : Data r Seven.initial (Seven.velocities 1) :=
  ⟨Box9.refl hr _,Box9.refl hr _⟩

theorem included (h : Data r Q V) (hp : Parameters a M)
    (hr : r ≤ 1/65536) (ha : a ≤ 1/65536) : Seven.Neighborhood M Q V :=
  ⟨hp.a.trans ha,hp.b.trans ha,hp.c.trans ha,hp.gravity.trans ha,
    h.position.nearby hr,h.velocity.nearby hr⟩

theorem Data.solves (h : Data r Q V) (hp : Parameters a M)
    (hr : r ≤ 1/65536) (ha : a ≤ 1/65536) :
    ∃! f, MaximalFlight M Q V univ f := by
  have hQ := (h.position.clear hr).ordinary (by norm_num)
  obtain ⟨D,F,H⟩ := spatial M Q V hQ
  have hz : 0 < Seven.yz M Q V := lt_trans (by norm_num) (included h hp hr ha).margin
  have hall := H.all _ _ hz.ne'
  subst D
  exact ⟨F,H,fun g hg => funext (fun t => (hg.unique H).2 (mem_univ t))⟩

def seed (ε : ℚ) : Box := startBox (problem 1) (2*ε) (2*ε)

theorem Data.at_seed (h : Data (ε:ℝ) Q V) (hr : ε ≤ 1/65536)
    (H : MaximalFlight M Q V D F) : At (seed ε) D F := by
  have hε : (ε:ℝ) ≤ 1/65536 := by simpa using (Rat.cast_le (K := ℝ)).mpr hr
  refine at_start ((h.position.clear hε).ordinary (by norm_num)) H ?_ ?_
  · rw [Enclosures.TestFlight.positions]
    simpa using h.position.norm
  rw [Enclosures.TestFlight.speeds]
  simpa using h.velocity.norm

end Newton.Family

end ThreeBody.Space
