module

public import ThreeBody.SpatialSideContinuation

/-! # An observation protocol using only the three labelled physical distances -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

/-- The pairwise distances in the order AB, BC, CA, at every physical time. -/
def History (D F : Set ℝ) (f g : ℝ → Triple3) :=
  D = F ∧ ∀ t ∈ D, distances (f t) = distances (g t)

/-- The value and derivatives up to n of each distance. No squared distances,
energy, angular momentum, velocities or direction measurements occur here. -/
def Observations (n : ℕ) (f g : ℝ → Triple3) :=
  ∀ i ≤ n,
    iteratedDeriv i (fun t => ‖(f t).2.1-(f t).1‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).2.1-(g t).1‖) 0 ∧
    iteratedDeriv i (fun t => ‖(f t).2.2-(f t).2.1‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).2.2-(g t).2.1‖) 0 ∧
    iteratedDeriv i (fun t => ‖(f t).1-(f t).2.2‖) 0 =
      iteratedDeriv i (fun t => ‖(g t).1-(g t).2.2‖) 0

lemma sqrt_row {X Y : Edge} (hx : 0 < X.row.s 0)
    (hs : Same n X.row.s Y.row.s) :
    Same n (fun t => ‖X.q t‖) (fun t => ‖Y.q t‖) := by
  simpa only [Edge.row,Real.sqrt_sq (norm_nonneg _)] using hs.root hx

lemma observe (P : Dynamics T i j k (observed f))
    (h : Three n (observed f) (observed g)) : Observations n f g := by
  have ha := sqrt_row P.first.pos h.a
  have hb := sqrt_row P.second.pos h.b
  have hc := sqrt_row P.third.pos h.c
  exact fun m hm => ⟨ha.jets _ hm,hb.jets _ hm,hc.jets _ hm⟩

lemma convert_obs (H : Dynamics T i j k (observed f))
    (K : Dynamics T i j k (observed g))
    (h : Observations n f g) : Three n (observed f) (observed g) := by
  have r := (H.regular n).1.sizes
  have s := (K.regular n).1.sizes
  have hh {x y : Trace} (a : Same n x x) (b : Same n y y)
      (he : ∀ m ≤ n, iteratedDeriv m x 0 = iteratedDeriv m y 0) :
      Same n (fun t => x t ^ 2) (fun t => y t ^ 2) :=
    Same.sq ⟨a.left,b.left,he⟩
  exact ⟨hh (sqrt_row H.first.pos r.a) (sqrt_row K.first.pos s.a) (fun m hm => (h m hm).1),
    hh (sqrt_row H.second.pos r.b) (sqrt_row K.second.pos s.b) (fun m hm => (h m hm).2.1),
    hh (sqrt_row H.third.pos r.c) (sqrt_row K.third.pos s.c) (fun m hm => (h m hm).2.2)⟩

end ThreeBody.Space.Sides
