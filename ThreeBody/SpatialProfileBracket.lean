module

public import ThreeBody.SpatialProfileWindow

/-! # Bracketing a continuous-time observation even across exact contact -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
lemma bracket {p : ℝ} (F : Sweep p k) (t : ℝ) :
    ∃ i m : ℕ, 10 ≤ t →
      |t-F.date i| ≤ 20 ∧ |t-F.date m| ≤ 20 ∧
      lengthAt F.f (F.date i) ≤ low F.f t ∧ low F.f t ≤ lengthAt F.f (F.date m) := by
  by_cases ht : 10 ≤ t
  · obtain ⟨n,hn,hn'⟩ := next_date F (show 0 ≤ t-10 by linarith)
    obtain ⟨j,hj,hj'⟩ := next_date F (show 0 ≤ t+10 by linarith)
    obtain ⟨i,hi,he⟩ := enclosing F n j (by linarith) hj
    obtain ⟨m,hm,hm'⟩ := next_date F (show 0 ≤ t by linarith)
    exact ⟨i,m,fun _ =>
      ⟨abs_le.mpr ⟨by linarith only [hj',hi.2],by linarith only [hn,hi.1]⟩,
       abs_le.mpr ⟨by linarith,by linarith⟩,he,observed_le _ ⟨hm,hm'⟩⟩⟩
  exact ⟨0,0,fun h => (ht h).elim⟩

lemma bracketing (G : ∀ j, Sweep (φ (u j)) (u j)) (hv : Tendsto v atTop atTop) :
    ∃ i m, Nearby G v i ∧ Nearby G v m ∧ ∀ᶠ j in atTop,
      lengthAt (G j).f ((G j).date (i j)) ≤ low (G j).f (v j) ∧
        low (G j).f (v j) ≤ lengthAt (G j).f ((G j).date (m j)) := by
  choose i m h using fun j => bracket (G j) (v j)
  have he := hv.eventually (eventually_ge_atTop 10)
  exact ⟨i,m,he.mono fun j hj => (h j hj).1,he.mono fun j hj => (h j hj).2.1,
    he.mono fun j hj => (h j hj).2.2⟩

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
