module

public import Skiff.Rejoin

@[expose] public section
noncomputable section
namespace Skiff
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable [Fintype ι]

structure Study (m : ι→ℝ) (I : Set ℝ) (q v : ℝ→Row ι ℝ) (u : Row ι ℝ) : Prop
    extends Exterior m I q v u where
  small : Small u
  shape : triangle u
  plane : ∀ᶠ t in atTop,flat (q t)
  rotates : ¬Plane I q

namespace Study

variable (p : Study m I q v u)
include p

theorem compass (a : Pair u i j) :
    ∃ Z, Compass (m i+m j) (Harbor.edge q i j) (Harbor.edge v i j) Z (field m u i Z)
      ∧ Compatible m u Z :=
  pair_result a p.toExterior p.plane p.rotates p.shape

theorem all (n : ℕ) : Slice u q v n := by
  induction n with
  | zero =>
    refine ⟨fun i=> grid_zero (site p.toExterior i),?_⟩
    intro i j b
    obtain ⟨_,e,_⟩:=p.compass b
    exact begin_pair (b.duo p.toExterior) e
  | succ n r =>
    refine ⟨r.next_points p.toExterior p.small,?_⟩
    intro i j b
    obtain ⟨_,e,_⟩:=p.compass b
    exact (r.pairs i j b).raise (b.duo p.toExterior) e
      (feedback p.toExterior r.points b (r.pairs i j b))

lemma steps (a : Pair u i j) (n : ℕ) :
    Step (Harbor.edge q i j) (Harbor.edge v i j) n := (p.all n).pairs i j a

end Study

end Skiff
