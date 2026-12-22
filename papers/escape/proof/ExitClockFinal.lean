import ExitClockAddress

/-! A phase identity on one actual outgoing arc holds across the scaled family. -/
namespace Three.ExitClock
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ExitFlight ExitInput
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {d : ℝ}


open ExitUniform

def scaled (m : Data) (g : ℝ) (v b q : Point) (h : Params→Track) (d s t : ℝ) : State :=
  (d • (t⁻¹ • ExitFamily.X m g v b q h t s), ExitFamily.Y m g v b q h t s)

theorem yield_law (p : Sol m g v b H)
    (c : TailChart.Branch m v (offset m v δ) h)
    (n : g≠0) (r : 0<d) (a : holds m g v b H d P) :
    ∀ᶠ s in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      RealPhase.observe (scaled m g v b (offset m v δ) h d s t) P = 0 := by
  obtain ⟨u,e⟩ := TailChart.solve m (free_zero p.away)
  have k:=sector e p.away r (curve e n p a)
  have w:=exchange (Z:=packet m g δ v b h) (large m g δ v b h) (fun s=>small c g s b) e.unique
  have y:=exchange (Z:=address g δ) (address_limit g δ) (address_cont g δ) k
  filter_upwards [w,y,eventually_gt_atTop (4:ℝ)] with s l z j
  filter_upwards [l,z,self_mem_nhdsWithin,(solution_near c g b).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))] with t t₁ t₂ pos sol
  rw [packet,data_eq m v b n j] at t₁
  have x := read n j sol (t₁ (sol.rescale (spot (s-4)))) d
  change scaled m g v b (offset m v δ) h d s t = _ at x
  rw [x]
  exact t₂ (div_pos (show 0<t from pos) (show 0<s by linarith))

end
end Three.ExitClock
