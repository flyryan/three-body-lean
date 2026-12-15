module

public import ThreeBody.SpaceFlyoutPeriGuarantee

/-! # A dyadic interval of safe launch velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
open Search (noise)

/-- The center has denominator dividing 2^(b+8). -/
def numerator (b : ℕ) (z : ℚ) : ℤ := ⌊z/noise (b+8)⌋ - 512

/-- The uncertainty allowed here covers a continuum of real inputs, including
five consecutive points of the same dyadic grid. -/
def Band (b : ℕ) (i : ℤ) (k : ℝ) : Prop :=
  |k-(i:ℝ)*(noise (b+8):ℝ)| ≤ 2*(noise (b+8):ℝ)

lemma snap (b : ℕ) (z : ℚ) :
    0 ≤ (z:ℝ) - ((numerator b z:ℝ) + 512)*(noise (b+8):ℝ) ∧
    (z:ℝ) - ((numerator b z:ℝ) + 512)*(noise (b+8):ℝ) < (noise (b+8):ℝ) := by
  let η := noise (b+8)
  have he : 0 < η := by unfold η noise; positivity
  have h₁ := (le_div_iff₀ he).mp (Int.floor_le (z/η))
  have h₂ := (div_lt_iff₀ he).mp (Int.lt_floor_add_one (z/η))
  have h₃ : 0 ≤ z - ((numerator b z:ℚ) + 512)*η ∧
      z - ((numerator b z:ℚ) + 512)*η < η := by
    dsimp [numerator, ← show η = noise (b+8) from rfl]
    push_cast
    constructor <;> linarith only [h₁,h₂]
  exact_mod_cast h₃

lemma Band.grid {i j : ℤ} (hij : |j-i| ≤ 2) :
    Band b i ((j:ℝ)*(noise (b+8):ℝ)) := by
  unfold Band
  rw [← sub_mul, abs_mul, abs_of_pos (Search.noise_pos _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (Search.noise_pos _).le

lemma dyadic {z : ℚ} (g : Curve φ) (hb : 8 ≤ b)
    (hz : |g.tuned-(z:ℝ)| ≤ (noise (b+8):ℝ)) (hd : Band b (numerator b z) k) :
    Window g (noise b:ℝ) k := by
  refine ⟨Search.noise_pos _,(Search.noise_decreases hb).trans (by norm_num [noise]),?_⟩
  have hη : (noise (b+8):ℝ) = (noise b:ℝ)/256 := by
    norm_num [noise,pow_add]; ring
  obtain ⟨hs,hs'⟩ := snap b z
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  obtain ⟨h₃,h₄⟩ := abs_le.mp hd
  rw [abs_le]
  constructor <;> linarith only [hs,hs',h₁,h₂,h₃,h₄,hη]

theorem Band.precision {z : ℚ} (g : Curve φ) (hb : 8 ≤ b)
    (hz : |g.tuned-(z:ℝ)| ≤ (noise (b+8):ℝ)) (hd : Band b (numerator b z) k) :
    Guaranteed (φ k) k (noise b:ℝ) :=
  (dyadic g hb hz hd).guarantee

end Tidal.Shooting.Depth

end ThreeBody.Space
