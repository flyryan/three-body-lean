module

public import Sail.Normal
public import Horizon.Weighted

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

/-- An identity valid at every instant on any open coplanar stretch, even
when the selected labels do not span a plane at that instant. -/
lemma instantaneous {t : ℝ} (run : Four.Physical m I q v) (e : t∈I)
    (h : ∀ᶠ s in 𝓝 t,leanOn (q s)) (σ : Label → ι) (x y z : V ℝ) :
    drift2 (row (q t ∘ σ) x) (row (q t ∘ σ) y) (row (q t ∘ σ) z)
      (row (v t ∘ σ) x) (row (v t ∘ σ) y) (row (v t ∘ σ) z)
      (row (force m (q t) ∘ σ) x) (row (force m (q t) ∘ σ) y)
      (row (force m (q t) ∘ σ) z)
      (cut σ (change m (q t) (v t) x)) (cut σ (change m (q t) (v t) y))
      (cut σ (change m (q t) (v t) z))=0 := by
  have l := run.open_time.eventually_mem e
  have d (u : V ℝ) := l.mono (fun s f => row_d (pick_d (run.first s f) σ) u)
  have g (u : V ℝ) := l.mono (fun s f => row_d (pick_d (run.second s f) σ) u)
  refine fourth (x:=fun s=>row (q s ∘ σ) x) (y:=fun s=>row (q s ∘ σ) y)
    (z:=fun s=>row (q s ∘ σ) z) (a:=fun s=>row (v s ∘ σ) x)
    (b:=fun s=>row (v s ∘ σ) y) (c:=fun s=>row (v s ∘ σ) z)
    (f:=fun s=>row (force m (q s) ∘ σ) x) (g:=fun s=>row (force m (q s) ∘ σ) y)
    (j:=fun s=>row (force m (q s) ∘ σ) z) ?_ (d x) (d y) (d z) (g x) (g y) (g z)
    (change_row run e x σ) (change_row run e y σ) (change_row run e z σ)
  filter_upwards [l,eventually_eventually_nhds.mpr h] with s i f
  exact drop run i f σ x y z

lemma tilted_zero (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (f : ∀ i,u i ⬝ᵥ z=r) (x y : V ℝ) (σ : Label → ι) :
    ∃ P Q U : V ps,
      Horizon.weighted 0
        (ribbon (row (u ∘ σ) x) (row (force m u ∘ σ) x))
        (ribbon (row (u ∘ σ) y) (row (force m u ∘ σ) y))
        (constV (row (b ∘ σ) z)) (constV (row (u ∘ σ) x)) (constV (row (u ∘ σ) y)) 0
        P Q (cut σ (sheet (predicted m u) (col (angle b z)))) U
        (cut σ (sheet (inferred m u) (shifted m u y)+sheet (predicted m u) (col (angle u y))))
        (cut σ (sheet (inferred m u) (col (angle b z))))=0 := by
  obtain ⟨P,hP⟩ := cut_acc s σ x
  obtain ⟨Q,hQ⟩ := cut_acc s σ y
  have R : Leads (fun t=>t^3 • row (force m (q t) ∘ σ) z)
      (cut σ (sheet (predicted m u) (col (angle b z)))) := by
    simp only [slice,←cut_scale]
    exact cut_head σ (f:=fun t=>t^3 • angle (force m (q t)) z) (normal_force s l f)
  have j (a : V ℝ) := cut_head σ
    (f:=fun t=>t^3 • change m (q t) (v t) a)
    (X:=sheet (inferred m u) (shifted m u a)+sheet (predicted m u) (col (angle u a)))
    (change_head s a)
  have k := cut_head σ (f:=fun t=>t^4 • change m (q t) (v t) z) (normal_change s l f)
  simp only [cut_scale] at j k
  refine ⟨P,Q,_,(weighted_head (cut_pos s σ x) (cut_pos s σ y) (cut_normal s l f σ)
    (cut_speed s σ x) (cut_speed s σ y) (normal_v s l f σ) hP hQ R (j x) (j y) k).zero ?_⟩
  obtain ⟨T,w⟩ := eventually_atTop.mp e
  filter_upwards [s.late,eventually_gt_atTop T,eventually_gt_atTop 0] with t a h ht
  have d (v : V ℝ) : row (atScale q t ∘ σ) v=t⁻¹ • row (q t ∘ σ) v :=
    row_scale_left (q t ∘ σ) v t⁻¹
  rw [d,d,balance ht.ne',instantaneous s.run a (x:=x) (y:=y) (z:=z)
    ((lt_mem_nhds h).mono (fun r b=>w r (le_of_lt b))),mul_zero]

end Sail
