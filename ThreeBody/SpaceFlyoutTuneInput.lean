module

public import ThreeBody.SpaceFlyoutLinkSample
public import ThreeBody.SpaceFlyoutRational
public import ThreeBody.SpatialCauchy

/-! # Executable named launches for the two adjustable velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
def unit : System := ⟨known 1,known 1,known 1,known 1,
  by simp,by simp,by simp,by simp⟩

lemma system_eq : unit.physical = mass := by simp [unit,System.physical,Tilt.mass]

def first : Point := ⟨known 1,known 0,known 0⟩
def second : Point := ⟨known 0,known 1,known 0⟩
def ray : Point := ⟨known (3/5),known (4/5),known 0⟩

def X : Trio :=
  (scaled (known 500) ray, scaled (known (-(1/2))) first, scaled (known (1/2)) first)

def speed (a u : Number) : Trio :=
  (scaled a ray, scaled u.half.negate second, scaled u.half second)

lemma first_eq : vec first = base := by norm_num [vec,first,Tilt.base]
lemma second_eq : vec second = normal := by norm_num [vec,second,Tilt.normal]
lemma ray_eq : vec ray = Tilt.axis := by norm_num [vec,ray,Tilt.axis]

lemma x_eq : points X = initial := by
  unfold X points Tilt.initial
  norm_num [vec_scaled,first_eq,ray_eq]

lemma speed_eq (a u : Number) : points (speed a u) = Tilt.velocity a.val u.val := by
  unfold speed points Tilt.velocity
  norm_num [vec_scaled,second_eq,ray_eq]

theorem valid : Ordinary X := by rw [Ordinary,x_eq];exact Tilt.ordinary

def distance (w : Trio) :=
  let y := Detect.look unit w
  numbers.dot3 y y

lemma distance_eq (w : Trio) :
    (distance w).val = ‖Tidal.Detection.observer mass (points w)‖^2 := by
  rw [distance,val_dot3,Detect.vec_look,system_eq,real_inner_self_eq_norm_sq]

def oriented (w v : Trio) :=
  let x := nextEdge w
  let y := nextEdge v
  (x.x.times y.y).minus (x.y.times y.x)

lemma oriented_eq (w v : Trio) :
    (oriented w v).val = Tidal.spin (points w) (points v) 2 := by
  unfold Tidal.spin
  rw [←Detect.vec_edge,←Detect.vec_edge]
  simp [oriented,vec,moment]

end Tune
end Enclosures

end ThreeBody.Space
