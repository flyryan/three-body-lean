module

public import ThreeBody.SpaceFlyoutScores

/-! # Testing the actual masses, positions and velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect

local infixl:70 " *ₙ " => Number.times
local infixl:65 " +ₙ " => Number.plus
local infixl:65 " -ₙ " => Number.minus

def look (s : System) (X : Trio) :=
  diff3 (scaled (s.b.plus s.c) (diff3 X.1 X.2.1)) (scaled s.c (nextEdge X))

@[simp] lemma vec_edge (X : Trio) : vec (nextEdge X) = pair (points X) := by
  simp only [nextEdge,vec_diff3,pair,points]

@[simp] lemma vec_look (s : System) (X : Trio) :
    vec (look s X) = Tidal.Detection.observer s.physical (points X) := by
  simp only [look,vec_diff3,vec_scaled,vec_edge,Number.val_plus]
  rfl

def measure (s : System) (X V : Trio) : Scores :=
  let x := nextEdge X
  let u := nextEdge V
  let y := look s X
  let w := look s V
  let p := s.b +ₙ s.c
  let k := s.g *ₙ p
  let χ := numbers.dot3 x x
  let ν := numbers.dot3 u u
  differences p k (s.g *ₙ s.a) (s.g *ₙ s.total)
    (known 4 *ₙ sqN k -ₙ χ *ₙ sqN ν) (known 256 *ₙ sqN (sqN k) *ₙ χ)
    (numbers.dot3 y y) (numbers.dot3 y w)
    (χ *ₙ ν -ₙ sqN (numbers.dot3 x u))

theorem measure_iff (s : System) (X V : Trio) :
    (measure s X V).Positive ↔
    Tidal.Detection.Test s.physical (points X) (points V) := by
  simp only [measure,differences_iff,val_dot3,vec_edge,vec_look,Number.val_plus,
    Number.val_times,Number.val_minus,Number.val_known,Rat.cast_ofNat,val_square,
    s.val_total,Tidal.Detection.Test,Tidal.spin,real_inner_self_eq_norm_sq,moment_norm]
  rw [←pow_mul (s.g.val * (s.b.val + s.c.val)) 2 2]
  rfl

/-- A finite-precision affirmative test on an observed state. -/
def snapshot (s : System) (X V : Trio) (n : ℕ) : Bool :=
  (measure s X V).pass n

theorem snapshot_sound {s : System} {X V : Trio} {n : ℕ}
    (h : snapshot s X V n = true) :
    Tidal.Detection.Test s.physical (points X) (points V) :=
  (measure_iff _ _ _).mp (Scores.sound h)

theorem snapshot_eventual {s : System} {X V : Trio}
    (h : Tidal.Detection.Test s.physical (points X) (points V)) :
    ∀ᶠ n in atTop, snapshot s X V n = true :=
  Scores.eventual ((measure_iff _ _ _).mpr h)

theorem snapshot_iff (s : System) (X V : Trio) :
    (∃ n, snapshot s X V n = true) ↔
    Tidal.Detection.Test s.physical (points X) (points V) :=
  ⟨fun ⟨_,h⟩ => snapshot_sound h,fun h => (snapshot_eventual h).exists⟩

end Detect
end Enclosures

end ThreeBody.Space
