module

public import ThreeBody.SpatialNoiseRange

/-! # When changing both velocities still gives zero probability of an exact collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
variable {x y z : ℝ} {hp : 1 ≤ p}
/-- Along a draw satisfying this condition, one collision index can
occur at most once. At fixed speed this only asks v to be injective. -/
def Separate (u v : ℝ → ℝ) :=
  ∀ x ∈ rightInterval, ∀ y ∈ rightInterval, x ≠ y → |u x-u y| < 384* |v x-v y|

lemma no_atoms (h : Perturb p d u v) (hd : d ≤ room) (hs : Separate u v) :
    (collision u v).Countable := by
  let term := fun i : ℕ => {k | ∃ hk : k ∈ rightInterval,
    v k = (Curve.constant (h k hk).1).contact i}
  have he (i : ℕ) : (term i).Subsingleton := by
    rintro x ⟨hx,ex⟩ y ⟨hy,ey⟩
    by_contra hne
    have ht := hs _ hx _ hy hne
    rw [ex,ey] at ht
    exact ht.not_ge (contact_speed (h x hx).1 (h y hy).1 i)
  refine (countable_iUnion fun i => (he i).countable).mono ?_
  intro k hk
  obtain ⟨i,hi⟩ := (contact_iff hk.1 (h k hk.1).1 (valid hd h hk.1)).mp hk
  exact mem_iUnion.mpr ⟨i,hk.1,hi⟩

theorem zero (h : Perturb p d u v) (hd : d ≤ room) (hs : Separate u v) :
    fraction (collision u v) = 0 := by
  unfold fraction Measure.real
  rw [(no_atoms h hd hs).measure_zero,ENNReal.toReal_zero,zero_div]

theorem injective_zero (hp : 1 ≤ p) (h : Adjustment d v) (hd : d ≤ room)
    (hi : InjOn v rightInterval) : fraction (collision (fun _ => p) v) = 0 := by
  refine zero (h.perturb hp) hd ?_
  intro x hx y hy he
  rw [sub_self,abs_zero]
  have hh := abs_pos.mpr (sub_ne_zero.mpr (show v x ≠ v y from fun h => he (hi hx hy h)))
  positivity

end Tidal.Shooting.Noise

end ThreeBody.Space
