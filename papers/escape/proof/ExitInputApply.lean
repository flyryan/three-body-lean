import ExitInputData

/-! The same reading works for both physical and displaced trajectories. -/
namespace Three.ExitInput
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight ExitLog
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track}


lemma distance (s t : ℝ) (v : Point) :
    ExitVariation.scaled t (s • v)=ExitVariation.scaled (t/s) v := by
  funext j
  simp only [ExitVariation.scaled,ImpulseSieve.speed,ImpulseSieve.norm2,edge_smul,mul_dot,dot_mul]
  rw [div_pow,div_div_eq_mul_div]
  ring

lemma read (n : g≠0) (e : 4<s)
    (p : Sol m (g*t) v (offset m v δ+t • b) H)
    (l : scale H (spot (s-4)) = h (data m (g*t) v (offset m v δ+t • b) (spot (s-4)))) :
    ExitVariation.scaled t (pos m (g*t) v (offset m v δ+t • b) H (s-4)) =
      ExitVariation.scaled (address g δ s t).1 (ExitLog.value m g v b h (address g δ s t)) := by
  rw [pos_spot p (by linarith),sub_add_cancel,TailPair.scaled,distance,
    ExitLog.value,data_eq m v b n e,←l]
  rfl

end
end Three.ExitInput
