module

public import Skiff.Radial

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

structure Binary (c : ℝ) (z w : ℝ→V ℝ) (Z A : V ℝ) : Prop extends Compass c z w Z A where
  regular : ∀ n, Step z w n
  stretch : Read (fun s=>Skiff.unit z s ^ 3) (pc (lead c)+pc (slope c Z A)*px)
  line : Tops (axis z) (fun k=>pc (Z k))
  drift : Tops (speed z w) (fun k=>pc (√(2*c)*Z k))

structure Logarithm (m : ι→ℝ) (u : Row ι ℝ) (q v : ℝ→Row ι ℝ) : Prop where
  position : ∀ i, Tops (fun s=>point q s i) (fun k=>pc (u i k)+pc (3*(-force m u i k))*px)
  velocity : ∀ i, Tops (fun s=>v (s^3) i) (fun k=>pc (u i k))
  family : ∀ i j, Pair u i j → ∃ Z, Binary (m i+m j)
    (Harbor.edge q i j) (Harbor.edge v i j) Z (field m u i Z) ∧ Compatible m u Z

namespace Study
variable (p : Study m I q v u)
include p

theorem position (i:ι) : Tops (fun s=>point q s i)
    (fun k=>pc (u i k)+pc (3*(-force m u i k))*px) := by
  apply refund (u:=u) p.run.mass i
  · have b:=home_read p.toExterior (fun n=>(p.all n).points) i
    unfold point
    simp only [mean_scale]
    exact b
  · exact fun j h l n=>difference p.toExterior i j h
      (p.steps ⟨h,l,p.small i j h l⟩ n)

theorem velocity (i:ι) : Tops (fun s=>v (s^3) i) (fun k=>pc (u i k)) := by
  refine refund (u:=u) (q:=fun s=>v (s^3)) p.run.mass i
    (flow_read p.toExterior (fun n=>(p.all n).points) i) ?_
  intro j h l n
  have a : Pair u i j:=⟨h,l,p.small i j h l⟩
  obtain ⟨_,e,_⟩:=p.compass a
  exact pace_grid (a.duo p.toExterior) e (p.steps a n).size (p.steps a n).rate

theorem readings : Logarithm m u q v := by
  refine ⟨p.position,p.velocity,?_⟩
  intro i j a
  obtain ⟨Z,e,l⟩:=p.compass a
  have b:=a.duo p.toExterior
  have f:=fun n=>feedback p.toExterior (p.all n).points a (p.steps a n)
  have h:=Ferry.vector a p.toExterior e.toParabolic e.bearing
  exact ⟨Z,⟨e,p.steps a,cubic b e h (p.steps a) f,
    vector_read b e (p.steps a) f,velocity_read b e (p.steps a) f⟩,l⟩

end Study

end Skiff
