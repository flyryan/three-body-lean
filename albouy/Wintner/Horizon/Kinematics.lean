module

public import Horizon.Triple
public import Tilt.Conserved
public import Four.Launch

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

variable {t : ℝ}

lemma row_d (h : HasDerivAt q b t) (n : V ℝ) :
    HasDerivAt (fun s => row (q s) n) (row b n) t := by
  exact hasDerivAt_pi.mpr fun i => Four.dot_deriv
    ((hasDerivAt_pi.mp h i.succ).sub (hasDerivAt_pi.mp h 0)) n

section
variable {f g h F G H : ℝ → V ℝ} {a b c : V ℝ}

lemma both_d (u : HasDerivAt f a t) (v : HasDerivAt g b t) :
    HasDerivAt (fun s => f s ⬝ᵥ g s) (a ⬝ᵥ g t + f t ⬝ᵥ b) t := by
  have r (i) := (hasDerivAt_pi.mp u i).mul (hasDerivAt_pi.mp v i)
  simp only [Matrix.vec3_dotProduct]
  convert ((r 0).add (r 1)).add (r 2) using 1
  ring

lemma tri_d (u : HasDerivAt f a t) (v : HasDerivAt g b t) (w : HasDerivAt h c t) :
    HasDerivAt (fun s => tri (f s) (g s) (h s))
      (tri a (g t) (h t) + tri (f t) b (h t) + tri (f t) (g t) c) t := by
  simpa only [tri,dotProduct_add,add_assoc] using both_d u (Tilt.cross_deriv v w)

def cd {R : Type} [CommRing R] (x y z a b c : V R) :=
  tri a b z+tri a y c+tri x b c

def dd {R : Type} [CommRing R] (x y z a b c p q r : V R) :=
  tri p y z + tri x q z + tri x y r + 2*cd x y z a b c

lemma tri_d_two (u : HasDerivAt f (F t) t) (v : HasDerivAt g (G t) t)
    (w : HasDerivAt h (H t) t) (k : HasDerivAt F a t) (l : HasDerivAt G b t)
    (j : HasDerivAt H c t) :
    HasDerivAt (fun s => tri (F s) (g s) (h s) + tri (f s) (G s) (h s) + tri (f s) (g s) (H s))
      (dd (f t) (g t) (h t) (F t) (G t) (H t) a b c) t := by
  convert ((tri_d k v w).fun_add (tri_d u l w)).fun_add (tri_d u v j) using 1
  unfold dd cd
  ring

lemma zero_d {s : ℝ → ℝ} {p : ℝ} (d : HasDerivAt s p t)
    (h : ∀ᶠ u in 𝓝 t, s u=0) : p=0 :=
  d.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h)

lemma zero_dd {s S : ℝ → ℝ} {p : ℝ} (d : HasDerivAt S p t)
    (h : ∀ᶠ u in 𝓝 t, s u=0)
    (h' : ∀ᶠ u in 𝓝 t, HasDerivAt s (S u) u) : p=0 := by
  apply zero_d d
  filter_upwards [eventually_eventually_nhds.mpr h,h'] with u e f
  exact zero_d f e

end

end Horizon
