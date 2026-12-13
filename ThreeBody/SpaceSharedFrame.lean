module

public import ThreeBody.SpaceSharedExtract
public import ThreeBody.SpatialInputProgram

/-! # A rational readout in the original physical frame for all nine position coordinates -/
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

open Enclosures (Problem)
variable {d : Problem}

def weight (d : Problem) : ℚ := d.a + d.b + d.c

def centroid (d : Problem) (X : Search.Positions) : Search.Point :=
  fun i => (weight d)⁻¹ * (d.a * X.1 i + d.b * X.2.1 i + d.c * X.2.2 i)

def translate (d : Problem) (target : ℚ) : Search.Point :=
  let x := centroid d d.X
  let v := centroid d d.V
  fun i => x i + target * v i

def absolute (d : Problem) (target : ℚ) (p : Point) : Search.Positions :=
  let k := weight d
  let q := p.positions (d.b/k) (d.c/k)
  let c := translate d target
  (q.1+c,q.2.1+c,q.2.2+c)

lemma total_ok (h : d.Valid) : (weight d:ℝ) = (d.system h).physical.total := by
  simp only [weight,Rat.cast_add,Masses.total,Problem.system,Enclosures.System.physical,
    Enclosures.Number.val_known]

lemma centroid_ok (h : d.Valid) (X : Search.Positions) :
    Search.point (centroid d X) = (d.system h).physical.center (Search.realize X) := by
  ext i
  simp [centroid,mul_add,Search.point,Search.realize,Masses.center,total_ok h,Problem.system,
    Enclosures.System.physical,Enclosures.Number.val_known]

lemma translate_ok (h : d.Valid) (target : ℚ) :
    Search.point (translate d target) =
    (d.system h).physical.center (Search.realize d.X) +
      (target:ℝ) • (d.system h).physical.center (Search.realize d.V) := by
  rw [←centroid_ok h,←centroid_ok h]
  ext i
  simp [translate,Search.point]

theorem absolute_ok (h : d.Valid) (target : ℚ) (p : Point) :
    Search.realize (absolute d target p) = roundedPosition (d.system h).physical
      (Search.realize d.X) (Search.realize d.V) target p.real := by
  have h₂ : ((d.b/weight d:ℚ):ℝ) = (d.system h).physical.m₂ / (d.system h).physical.total := by
    rw [Rat.cast_div,total_ok h]
    simp only [Problem.system,Enclosures.System.physical,Enclosures.Number.val_known]
  have h₃ : ((d.c/weight d:ℚ):ℝ) = (d.system h).physical.m₃ / (d.system h).physical.total := by
    rw [Rat.cast_div,total_ok h]
    simp only [Problem.system,Enclosures.System.physical,Enclosures.Number.val_known]
  rw [roundedPosition,restoreAt,←translate_ok h,←p.positions_eq h₂ h₃]
  simp only [absolute,Search.realize,Enclosures.point_add]
  rfl

end Shared
end Horizon

end ThreeBody.Space
