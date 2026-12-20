module

public import Jetty.Read

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {u v : ℝ→ℝ}
namespace Flow

lemma add (a:Flow f g) (b:Flow h k) : Flow (fun s=>f s+h s) (fun s=>g s+k s) := by
  filter_upwards [a,b] with s i j
  convert i.fun_add j using 1
  ring

lemma sub (a:Flow f g) (b:Flow h k) : Flow (fun s=>f s-h s) (fun s=>g s-k s) := by
  filter_upwards [a,b] with s i j
  convert i.fun_sub j using 1
  ring

lemma mul (a:Flow f g) (b:Flow h k) :
    Flow (fun s=>f s*h s) (fun s=>g s*h s+f s*k s) := by
  filter_upwards [a,b] with s i j
  convert i.fun_mul j using 1
  ring

lemma div (a:Flow f g) (b:Flow h k) (c:∀ᶠ s in atTop,h s≠0) :
    Flow (fun s=>f s/h s) (fun s=>(g s*h s-f s*k s)/h s^2) := by
  filter_upwards [a,b,c] with s i j r
  convert i.fun_div j r using 1
  ring

lemma cubic : Flow (fun s=>s^3) (fun s=>s^3) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s m
  convert hasDerivAt_pow 3 s using 1
  norm_num;field_simp

lemma reg (a:Flow f g) : ∀ᶠ s in atTop, DifferentiableAt ℝ f s :=
  a.mono fun _ d=>d.differentiableAt

lemma congr (a:Flow f g) (b:g=ᶠ[atTop] k) : Flow f k := by
  filter_upwards [a,b] with s i j
  rwa [←j]

lemma unique (a:Flow f g) (b:Flow h k) (e:f=ᶠ[atTop] h) : g=ᶠ[atTop] k := by
  obtain ⟨T,u⟩:=eventually_atTop.1 e
  filter_upwards [a,b,eventually_gt_atTop T,eventually_gt_atTop (0:ℝ)] with s i j x y
  have v : h=ᶠ[𝓝 s] f :=
    (lt_mem_nhds x).mono fun t d=>(u t (le_of_lt d)).symm
  have w:=(i.congr_of_eventuallyEq v).unique j
  field_simp at w
  exact w

end Flow

end Jetty
