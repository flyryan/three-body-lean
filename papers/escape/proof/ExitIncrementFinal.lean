import ExitIncrementTrack

/-! Take the joint first variation of the position and the velocity correction. -/
namespace Three.ExitIncrement
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitDifferential
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


def pair (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  (X m g v b q h t s,W m g v b q h t s)

def variation (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  (Z m g v b q h 0 s,ExitIncrement.rate m g v b q h s)

lemma first (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (fun z : ℝ × ℝ=>z.1⁻¹ • (X m g v b q h z.1 z.2-X m g v b q h 0 z.2))
      (around s) (𝓝 (Z m g v b q h 0 s)) := by
  have j : ∀ᶠ z in around s, 0<z.1 := tendsto_fst.eventually self_mem_nhdsWithin
  apply (ExitParameters.shift c g b (scale_limit s) tendsto_snd e).congr'
  filter_upwards [j] with z w
  rw [X_zero,X_eq,add_sub_cancel_left,inv_smul_smul₀ w.ne']

theorem both (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (e : 1<s) :
    Tendsto (fun z : ℝ × ℝ=>z.1⁻¹ • (pair m g v b q h z.1 z.2-pair m g v b q h 0 z.2))
      (around s) (𝓝 (variation m g v b q h s)) :=
  (first c g b e).prodMk_nhds (ExitIncrement.joint c g b e)

end
end Three.ExitIncrement
