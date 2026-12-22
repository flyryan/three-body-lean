import ExitVariationLengths

/-! Limits of the first changes at a fixed physical time. -/
namespace Three.ExitVariation
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology Set ExitLift ExitPlane ImpulseSieve ExitLine ExitRead 
variable {v w q x y : Point} {m : Data} {δ g s t : ℝ} {j : Edge}
  {G D : ℝ → Point} {f : MvPolynomial Edge ℝ}


open ExitLowest ExitRank

lemma edge_cont (e : Edge) (i : Fin 3) : Continuous (fun x:Point=>edgeAt x e i) := by
  cases e <;> simp only [RealPhase.at_z,Pi.add_apply,RealPhase.at_x,RealPhase.at_y] <;> fun_prop

lemma length_cont (e : Edge) : Continuous (fun x:Point=>speed x e) := by
  have h (i : Fin 3):= (edge_cont e i).mul (edge_cont e i)
  exact ((h 0).add (h 1)).add (h 2)

lemma proj_cont (w : Point) (e : Edge) : Continuous (fun x:Point=>ExitPlane.slope w x e) := by
  have h (i : Fin 3):= continuous_const (y:=edgeAt w e i) |>.mul (edge_cont e i)
  exact continuous_const.mul (((h 0).add (h 1)).add (h 2))

lemma limit {Y : ℝ→Point} (x : Point) (h : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 y)) (e : Edge) :
    Tendsto (fun t=>correction x Y t e) (𝓝[>] (0:ℝ)) (𝓝 (ExitPlane.slope x y e)) := by
  have a := (proj_cont x e).continuousAt.tendsto.comp h
  have b := (length_cont e).continuousAt.tendsto.comp h
  have c : Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_mul,add_zero] using! a.add (c.mul b)

end
end Three.ExitVariation
