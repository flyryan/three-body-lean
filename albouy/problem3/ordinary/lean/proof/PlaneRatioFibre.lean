import PlaneRatioProject

/-! Each value of a nonconstant rational invariant would violate the variation test. -/
namespace Three.PlaneRatio
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Axes n} {w x y : Coord} {r : Snapshot} {S : Set Snapshot} {f g : Phase}


open PlanePath

def ratio (m : Data) (h : ℝ) (ℓ : V ℝ) (A : Axes n) (g f : Phase) (w : Coord) :=
  value m h ℓ A f w / value m h ℓ A g w

lemma numerator {t : ℝ} (a : compatible n ℓ) (k : ready m h ℓ A w)
    (u : value m h ℓ A g w ≠ 0) (y : ratio m h ℓ A g f w = t) :
    observe (relative (flight m h ℓ A w)) (f - sc t * g) = 0 := by
  rw [map_sub,map_mul,read_scalar (lifted a k).1.1.1.1,sub_eq_zero]
  exact (div_eq_iff u).mp y

lemma follow {t : ℝ} (a : compatible n ℓ) (k : ready m h ℓ A w)
    (z : LevelRatio.bracket m g f ∈ equationsOf (slice m h ℓ n))
    (u : value m h ℓ A g w ≠ 0) (y : ratio m h ℓ A g f w = t) :
    f - sc t * g ∈ Trace.ideal m (flight m h ℓ A w) := by
  have p := (lifted a k).1.1
  have v := invariant_set (m:=m) (S:=slice m h ℓ n) (fun _ l => l.1.1)
    (PlaneGap.properties m h a).1
  apply ChoosePlane.propagate (g:=g) _ u (numerator a k u y)
  rw [LevelRatio.subtract]
  exact Symmetry.maximal m.law (Family.vanishes p) v z

lemma small_fibers {U : Set Coord} (a : compatible n ℓ)
    (z : LevelRatio.bracket m g f ∈ equationsOf (slice m h ℓ n))
    (v : ∀ t : ℝ, f - sc t * g ∉ equationsOf (slice m h ℓ n))
    (u : ∀ w ∈ U, ready m h ℓ A w ∧ value m h ℓ A g w ≠ 0) :
    small U (ratio m h ℓ A g f) := by
  intro t i c
  let V := {w ∈ U | ratio m h ℓ A g f w = t}
  have b : ∀ w ∈ V, ready m h ℓ A w := fun w j => (u w j.1).1
  obtain ⟨F,k,d⟩ := obstruction a b
    (fun w j => follow a (b w j) z (u w j.1).2 j.2) (v t) i c
  exact ⟨F,k,fun w y t => d w ⟨y,t⟩⟩

end
end Three.PlaneRatio
