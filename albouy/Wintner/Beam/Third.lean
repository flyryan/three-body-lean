module

public import Beam.Pluck

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}

def third {R : Type} [CommRing R] (x y z a b c p q r : V R) :=
  tri p b z+tri a q z+tri a b c+
  (tri p y c+tri a b c+tri a y r)+
  (tri a b c+tri x q c+tri x b r)

lemma third_d {t : ℝ} {x y z a b c : ℝ → V ℝ} {p q r : V ℝ}
    (dx : HasDerivAt x (a t) t) (dy : HasDerivAt y (b t) t) (dz : HasDerivAt z (c t) t)
    (da : HasDerivAt a p t) (db : HasDerivAt b q t) (dc : HasDerivAt c r t)
    (h : ∀ᶠ s in 𝓝 t,cd (x s) (y s) (z s) (a s) (b s) (c s)=0) :
    third (x t) (y t) (z t) (a t) (b t) (c t) p q r=0 :=
  zero_d (((tri_d da db dz).fun_add (tri_d da dy dc)).fun_add (tri_d dx db dc)) h

lemma vanish (s : Separate m I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (σ : Label → ι) (x y z : V ℝ) :
    ∀ᶠ t in atTop,
      third (row (q t ∘ σ) x) (row (q t ∘ σ) y) (row (q t ∘ σ) z)
        (row (v t ∘ σ) x) (row (v t ∘ σ) y) (row (v t ∘ σ) z)
        (row (force m (q t) ∘ σ) x) (row (force m (q t) ∘ σ) y)
        (row (force m (q t) ∘ σ) z)=0 := by
  obtain ⟨T,k⟩ := eventually_atTop.mp e
  filter_upwards [s.late,eventually_gt_atTop T] with t h r
  have d := row_d (pick_d (s.run.first t h) σ)
  have w := row_d (pick_d (s.run.second t h) σ)
  refine third_d (x:=fun t => row (q t ∘ σ) x) (y:=fun t => row (q t ∘ σ) y)
    (z:=fun t => row (q t ∘ σ) z) (a:=fun t => row (v t ∘ σ) x)
    (b:=fun t => row (v t ∘ σ) y) (c:=fun t => row (v t ∘ σ) z)
    (d x) (d y) (d z) (w x) (w y) (w z) ?_
  filter_upwards [s.run.open_time.eventually_mem h,lt_mem_nhds r] with a p f
  exact drop s.run p ((lt_mem_nhds f).mono (fun b e => k b (le_of_lt e))) σ x y z

def reduced {R : Type} [CommRing R] (l : R) (x y z a b c p q r : V R) :=
  tri a q z + tri a y r +
    l*(tri p b z+tri p y c+3*tri a b c+tri x q c+tri x b r)

lemma scale (x y z a b c p q r : V ℝ) {t : ℝ} (e : 0<t) :
    reduced (1/t) (t⁻¹ • x) y z a (t^2 • b) (t^2 • c)
      (t^2 • p) (t^3 • q) (t^3 • r)=t^3*third x y z a b c p q r := by
  simp only [third,reduced,tri_mul₁,tri_mul₂,tri_mul₃]
  field_simp
  ring

lemma reduced_head {x y z a b c p q r : ℝ → V ℝ} {X Y Z A B C P Q R : V ps}
    (hx : Leads x X) (hy : Leads y Y) (hz : Leads z Z)
    (ha : Leads a A) (hb : Leads b B) (hc : Leads c C)
    (hp : Leads p P) (hq : Leads q Q) (hr : Leads r R)
    (h : ∀ᶠ t in atTop,reduced (1/t) (x t) (y t) (z t) (a t) (b t) (c t)
      (p t) (q t) (r t)=0) :
    tri A Q Z + tri A Y R=0 := by
  have u := (ha.det hq hz).add (ha.det hy hr)
  have w := ((((hp.det hb hz).add (hp.det hy hc)).add
    ((head_nat 3).mul (ha.det hb hc))).add (hx.det hq hc)).add (hx.det hb hr)
  simpa only [zero_mul,add_zero] using (u.add (head_unit.mul w)).zero h

end Beam
