module

public import Horizon.Cancellation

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

def drift2 {R : Type} [CommRing R] (x y z a b c p q r u v w : V R) :=
  dd a b z p q c u v r + dd a y c p b r u q w + dd x b c a q r p v w

/-- Fourth-order coplanarity condition. The derivative occurs only on
the acceleration and only to first order. -/
theorem fourth {t : ℝ} {f g j : ℝ → V ℝ}
    {x y z a b c : ℝ → V ℝ} {F G J : V ℝ}
    (h : ∀ᶠ s in 𝓝 t, cd (x s) (y s) (z s) (a s) (b s) (c s)=0)
    (hx : ∀ᶠ s in 𝓝 t, HasDerivAt x (a s) s)
    (hy : ∀ᶠ s in 𝓝 t, HasDerivAt y (b s) s)
    (hz : ∀ᶠ s in 𝓝 t, HasDerivAt z (c s) s)
    (ha : ∀ᶠ s in 𝓝 t, HasDerivAt a (f s) s)
    (hb : ∀ᶠ s in 𝓝 t, HasDerivAt b (g s) s)
    (hc : ∀ᶠ s in 𝓝 t, HasDerivAt c (j s) s)
    (df : HasDerivAt f F t) (dg : HasDerivAt g G t) (dj : HasDerivAt j J t) :
    drift2 (x t) (y t) (z t) (a t) (b t) (c t) (f t) (g t) (j t) F G J=0 := by
  have dx := hx.self_of_nhds
  have dy := hy.self_of_nhds
  have dz := hz.self_of_nhds
  have da := ha.self_of_nhds
  have db := hb.self_of_nhds
  have dc := hc.self_of_nhds
  refine zero_dd (((tri_d_two (F:=f) (G:=g) (H:=c) da db dz df dg dc).fun_add
    (tri_d_two (F:=f) (G:=b) (H:=j) da dy dc df db dj)).fun_add
    (tri_d_two (F:=a) (G:=g) (H:=j) dx db dc da dg dj)) h ?_
  filter_upwards [hx,hy,hz,ha,hb,hc] with s d e l r u v
  exact ((tri_d r u l).fun_add (tri_d r e v)).fun_add (tri_d d u v)

lemma dynamics {t : ℝ} (run : Four.Physical m I q v) (tI : t∈I)
    (h : ∀ᶠ s in 𝓝 t, Flat (q s)) (x y z : V ℝ) {F G J : V ℝ}
    (df : HasDerivAt (fun s => row (force m (q s)) x) F t)
    (dg : HasDerivAt (fun s => row (force m (q s)) y) G t)
    (dj : HasDerivAt (fun s => row (force m (q s)) z) J t) :
    drift2 (row (q t) x) (row (q t) y) (row (q t) z)
      (row (v t) x) (row (v t) y) (row (v t) z)
      (row (force m (q t)) x) (row (force m (q t)) y) (row (force m (q t)) z) F G J=0 := by
  have l := run.open_time.eventually_mem tI
  have d (u : V ℝ) := l.mono (fun s e => row_d (run.first s e) u)
  have e (u : V ℝ) := l.mono (fun s e => row_d (run.second s e) u)
  exact fourth (x:=fun s => row (q s) x) (y:=fun s => row (q s) y) (z:=fun s => row (q s) z)
    (a:=fun s => row (v s) x) (b:=fun s => row (v s) y) (c:=fun s => row (v s) z)
    (f:=fun s => row (force m (q s)) x) (g:=fun s => row (force m (q s)) y)
    (j:=fun s => row (force m (q s)) z) (((l.and (eventually_eventually_nhds.mpr h)).mono fun s w =>
    drift_vanish run w.1 w.2 x y z)) (d x) (d y) (d z) (e x) (e y) (e z) df dg dj

end Horizon
