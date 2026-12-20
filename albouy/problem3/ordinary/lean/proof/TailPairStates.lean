import TailPairReading

/-! Remove or restore the linear factor in distance and position. -/
namespace Three.TailPair
noncomputable section
open RealPhase TailKernel TailChart TailFlight PathForce Filter Topology
variable {m : Data} {a b : Point} {k T s : ℝ} {H : Track}

variable {H' : Track}

def raw (m : Data) (k : ℝ) (a b : Point) (H : Track) (T : ℝ) : State :=
  (pos m k a b H T, vel m k a H T)

structure Join (s : ℝ) (f g : ℝ → State) : Prop where
  q : ∀ i, EndShift.pair s (fun t => (f t).1 i) (fun t => (g t).1 i)
  p : ∀ i, EndShift.pair s (fun t => (f t).2 i) (fun t => (g t).2 i)
  length : ∀ e : Edge, EndShift.pair s (fun t => dist (f t).1 e) (fun t => dist (g t).1 e)
  recip : ∀ e : Edge, EndShift.pair s (fun t => (dist (f t).1 e)⁻¹) (fun t => (dist (g t).1 e)⁻¹)

theorem enlarge {f g : ℝ → ℝ} (w : EndShift.pair s f g) :
    EndShift.pair s (fun t => (t+4) * f t) (fun t => (t+4)*g t) := by
  simpa only [one_mul] using
    (((EndShift.pair.time s 1).add (EndShift.pair.const s 4)).mul w)

theorem pos_input (u : Sol m k a b H) (i : Idx) :
    (fun t => (t+4) * (normalized m k a H t).1 i) =ᶠ[atTop]
      (fun t => (raw m k a b H t).1 i) := by
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with t h
  exact congrFun (pos_spot u h).symm i

theorem dist_input (u : Sol m k a b H) (e : Edge) :
    (fun t => (t+4) * dist (normalized m k a H t).1 e) =ᶠ[atTop]
      (fun t => dist (raw m k a b H t).1 e) := by
  filter_upwards [eventually_gt_atTop (-3:ℝ)] with t h
  simp only [raw,normalized,pos_spot u h,dist_smul,abs_of_pos (by linarith : 0<t+4)]

theorem recip_input (u : Sol m k a b H) (e : Edge) (s : ℝ) :
    (fun t => z (input s t) / dist (normalized m k a H t).1 e) =ᶠ[atTop]
      (fun t => (dist (raw m k a b H t).1 e)⁻¹) := by
  filter_upwards [dist_input u e, eventually_gt_atTop (0:ℝ)] with t w h
  have j := clock_eq (by linarith : -3<t)
  have c : clock t ^ 2 = (t+4)⁻¹ := eq_inv_of_mul_eq_one_right j
  rw [←w,z_input s h,c,mul_inv,div_eq_mul_inv]

theorem common (u : Sol m k a b H) (v : Sol m k a (alter m k a b s) H') :
    Join s (raw m k a b H) (raw m k a (alter m k a b s) H') := by
  have i : AnalyticAt ℝ (fun x : XY × State => x.2.1) (0,a,a) :=
    analyticAt_fst.comp analyticAt_snd
  have j : AnalyticAt ℝ (fun x : XY × State => x.2.2) (0,a,a) :=
    analyticAt_snd.comp analyticAt_snd
  have d (e : Edge) : AnalyticAt ℝ (fun x : XY × State => dist x.2.1 e) (0,a,a) :=
    dist_an i u.away e
  have k' : AnalyticAt ℝ (fun x : XY × State => z x.1) (0,a,a) :=
    z_an.comp_of_eq analyticAt_fst rfl
  constructor
  · intro l
    exact congr_pair (enlarge (read u v (coord i l))) (pos_input u l) (pos_input v l)
  · intro l
    exact read u v (coord j l)
  · intro e
    exact congr_pair (enlarge (read u v (d e))) (dist_input u e) (dist_input v e)
  · intro e
    have n : AnalyticAt ℝ (fun x : XY × State => z x.1 / dist x.2.1 e) (0,a,a) :=
      k'.div (d e) (u.away e)
    exact congr_pair (read u v n) (recip_input u e 0) (recip_input v e s)

end
end Three.TailPair
