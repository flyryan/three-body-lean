module

public import ParabolicEscape.Limits

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}

structure Tail (K:ℝ) (D U:Chart) (F:Chart→Chart) (x v:ℝ→Chart) : Prop where
  rising : ∀ᶠ t in atTop, 0<x t 0
  speed : ∀ᶠ t in atTop, HasDerivAt x (v t) t
  accel : ∀ᶠ t in atTop, HasDerivAt v (((x t 0)^2)⁻¹ • D+F (x t)) t
  linear : Tendsto (fun t=>t⁻¹ • x t) atTop (𝓝 U)
  slope : Tendsto v atTop (𝓝 U)
  pair : Tendsto (fun t=>age t^4*x t 0) atTop (𝓝 K)
  height : Tendsto (fun t=>x t 4) atTop (𝓝 1)

theorem existence (g:Outline K D U A B F)
    (i:U 4=0) (j:A 4=0) (k:F U 4=0) (l:B 4=1) :
    ∃ x v, Tail K D U F x v := by
  obtain ⟨a,h,c,b,e⟩:=solve B g.pos g.norm g.flat
  have p:∀ᶠ t in atTop,|age t|^7≤K/100 :=
    (age_limit.abs.pow 7).eventually (ge_mem_nhds (by
      have := g.pos
      simpa using (show 0<K/100 by positivity)))
  have s:=age_small c.pos
  refine ⟨orbit U A B (F U) h,flight U A (F U) (combined K D F U A B) h,
    ?_,?_,?_,orbit_limit b,flight_limit c b,gap_limit g b,?_⟩
  · exact (s.and p).mono fun _ w=>(pull g b w.1.1 w.2).1
  · exact s.mono fun _ w=>orbit_deriv c b e w.1 w.2
  · filter_upwards [s,p] with t r w
    rw [←(pull g b r.1 w).2]
    exact flight_deriv c b r.1 r.2
  · simpa only [l] using last_limit (B:=B) b i j k

end ParabolicEscape
