module

public import ThreeBody.SpaceSharedAligned
public import ThreeBody.SpatialCauchy

/-! # A materialized coefficient stream at any requested precision -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

open Arithmetic
variable {p q : Point} {w : Array Point} {c : Circuit.Plan} {d₀ : Enclosures.Input}
  {C : Cache Point} {target tol : ℚ}

open Enclosures

/-- Precision of the actual interval calculation. All passes land at a
multiple of 32, including after precision doubling. -/
def bitDepth (k j : ℕ) := Enclosures.scale (roundUp k) j

lemma bitDepth_mod (k j : ℕ) : bitDepth k j % 32 = 0 := by
  unfold bitDepth Enclosures.scale roundUp
  exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by omega) _)

@[noinline] def probeTable (c : Circuit.Plan) (d₀ : Input) (m k j : ℕ) :
    Option (Array Point) :=
  let n := bitDepth k j
  let t := fastTable c d₀ (m-1) n
  if precise t m n k then some (takeTable t m n) else none

def Ready (c : Circuit.Plan) (d₀ : Input) : Prop :=
  ∀ m k, ∃ j, (probeTable c d₀ m k j).isSome = true

lemma ready (c : Circuit.Plan) (hd : Describes d₀ M e (width M e) I) :
    Ready c d₀ := by
  intro m k
  obtain ⟨j,hj⟩ := hd.available c m (roundUp k)
  refine ⟨j,?_⟩
  have hw : precise (Enclosures.generate c d₀ (m-1) (bitDepth k j)) m (bitDepth k j) k = true := by
    apply decide_eq_true
    intro i a
    exact (fine_iff _ _ _).mpr (((fine_iff _ _ _).mp
      (of_decide_eq_true hj i a)).trans (noise_down (roundUp_spec k).1))
  simp only [probeTable,fastTable_eq,hw,ite_true,Option.isSome_some]

def sampleTable (c : Circuit.Plan) (d₀ : Input) (h : Ready c d₀) (m k : ℕ) :
    Array Point × ℕ :=
  (seekValue (probeTable c d₀ m k) (h m k) 0 (Nat.zero_le _)).val

lemma sampleTable_runs (h : Ready c d₀) (m k : ℕ) :
    (sampleTable c d₀ h m k).2 = Nat.find (h m k) + 1 :=
  (seekValue (probeTable c d₀ m k) (h m k) 0 (Nat.zero_le _)).property.2

theorem sampleTable_ok (hd : Describes d₀ M e (width M e) I)
    (h : Ready c d₀) (m k : ℕ) :
    let w := (sampleTable c d₀ h m k).1
    w.size = m ∧ ∀ j < m,
      ‖coeffs M e I j - (getPoint w j).real‖ ≤ 2*(Search.noise k:ℝ) := by
  obtain ⟨⟨w,z⟩,hw,he⟩ := (show ∃ r, probeTable c d₀ m k (Nat.find (h m k)) = some r.1 ∧
      r = sampleTable c d₀ h m k from
    ⟨_,(seekValue (probeTable c d₀ m k) (h m k) 0 (Nat.zero_le _)).property.1,rfl⟩)
  rw [←he]
  simp only [probeTable,fastTable_eq] at hw
  split at hw
  · next hh =>
      cases hw
      refine ⟨by simp only [takeTable,Array.size_ofFn],?_⟩
      intro i hi
      apply Point.error (Search.noise_pos _).le
      intro a
      rw [takeTable_eq _ _ _ hi]
      exact (((hd.entry c (show i ≤ m-1 by omega) a).holds _).accurate
        (of_decide_eq_true hh ⟨i,hi⟩ a))
  contradiction

end Shared
end Horizon

end ThreeBody.Space
