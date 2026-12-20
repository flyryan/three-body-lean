module

public import Skiff.Offsets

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

structure Output (m : ι→ℝ) (u : Row ι ℝ) (q v : ℝ→Row ι ℝ) : Prop
    extends Logarithm m u q v where
  centres : ∀ i, ∃ X,Tendsto (shift m u q i) atTop (𝓝 X)
  lags : ∀ i j, Pair u i j → ∃ Z b, Binary (m i+m j)
    (Harbor.edge q i j) (Harbor.edge v i j) Z (field m u i Z) ∧
    Compatible m u Z ∧
    Tendsto (lag (Harbor.edge q i j) (m i+m j) Z (field m u i Z)) atTop (𝓝 b)

theorem Study.output (p : Study m I q v u) : Output m u q v := by
  refine ⟨p.readings,p.centre_offset,?_⟩
  intro i j a
  obtain ⟨Z,e,l⟩:=p.readings.family i j a
  have g:=feedback p.toExterior (p.all 1).points a (e.regular 1)
  have b:=Ferry.vector a p.toExterior e.toParabolic e.bearing
  obtain ⟨c,d⟩:=pair_offset (a.duo p.toExterior) e.toCompass b (e.regular 1) g
  exact ⟨Z,c,e,l,d⟩

section

variable [DecidableEq ι] {G : ℝ}
    (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (apart : ∀ t ∈ I, Four.Apart (q t))
    (dq : ∀ t ∈ I, HasDerivAt q (v t) t)
    (dv : ∀ t ∈ I, ∀ i, HasDerivAt (fun u => v u i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j - q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (groups : Small u)
    (tri : ∃ o l k, (u l-u o) ⨯₃ (u k-u o)≠0)
    (planar : ∀ᶠ t in atTop, flat (q t))
include hG hm op conn apart dq dv late limit groups tri planar


/-- In all nonfixed, eventually coplanar motions that separate into at least
three noncollinear limiting velocities, each occurring at most twice, positions,
velocities and rescaled inner pairs have expansions to every order. The largest
log terms obey explicit formulas, including the tidal correction in the pairs. -/
theorem moving_plane (rotates : ¬Plane I q) : Output (fun i=>G*m i) u q v := by
  have a : Study (fun i=>G*m i) I q v u :=
    ⟨⟨Four.newton hG hm op conn apart dq dv,late,limit⟩,groups,tri,planar,rotates⟩
  exact a.output

end

end Skiff
