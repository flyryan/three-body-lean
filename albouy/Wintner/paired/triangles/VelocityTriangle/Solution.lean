module

public import VelocityTriangle.Match

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

/-- Solve the chart equation without assuming the leading derivative of
the regular force vanishes in the direction of the slow displacement. -/
theorem Profile.solution (g:Profile K D U A B F)
    (i:U 4=0) (j:A 4=0) (k:F U 4=0) (l:B 4=1) :
    ∃ x v, Tail K D U F x v := by
  obtain ⟨W,f⟩:=g.has_tide
  let C:=resonant K A W
  let L:=adjust W C
  obtain ⟨a,h,c,b,e⟩:=fixed B C L g.pos g.norm f
  have p:=age_limit.eventually (eventually_safe C L g.pos)
  have s:=age_small c.pos
  have z (t:ℝ):=match_rate g.pos g.first g.lead W (age t)
  refine ⟨place U A B C L (F U) h,speed U A C L (F U) (driving K D F U A B C L W) h,
    ?_,?_,?_,upper_limit b,velocity_limit c b,g.gap_limit b,?_⟩
  · exact (s.and p).mono fun t w=>(g.force (z t) b w.1.1 w.2).1
  · exact s.mono fun _ w=>place_deriv c b e w.1 w.2
  · filter_upwards [s,p] with t r w
    rw [←(g.force (z t) b r.1 w).2]
    exact speed_deriv c b r.1 r.2
  · simpa only [l] using height_limit (B:=B) (C:=C) (L:=L) b i j k

end VelocityTriangle
