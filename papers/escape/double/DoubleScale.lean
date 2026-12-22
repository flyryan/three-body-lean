import DoublePanel

/-! Use the first position to normalize both dates. Each response
polynomial uses its own position internally. -/
namespace Three.DoubleScale
noncomputable section
open RealPhase (Point State)
open ExitPlane ExitFamily ExitWave ExitSensor TailChart DoubleClock DoublePanel
open DoubleFinite Outward.Example Filter Topology
variable {v b : Point} {h : Params → Track} {A B : Observe} {s t : ℝ}

abbrev Labels := Option (Option (Index Five))
abbrev off (v : Point) := offset m v 1

def wt : Option (Index Five) → ℕ
  | none => 1
  | some (.inl _) => 0
  | some (.inr _) => 4

def frame (v : Point) (A : Observe) (M N : Five → Observe) (T : ℝ) (z : Bool → State) :
    Labels → ℝ
  | none => A (z false).1
  | some none => T
  | some (some (.inl j)) =>
    DoublePanel.observe v true j ((z true).1-(rate true*T) • v) +
    DoublePanel.observe v false j ((z false).1-(rate false*T) • v)
  | some (some (.inr (d,j))) =>
    ExitPaired.signal m 1 v (off v) A (M j) (N j) (z d).1 (z d).2

def state (v b : Point) (h : Params → Track) (s t : ℝ) : State :=
  (t⁻¹ • X m 1 v b (off v) h t s,Y m 1 v b (off v) h t s)

def sample (v b : Point) (h : Params → Track) (A : Observe) (M N : Five → Observe) (s t : ℝ) :=
  frame v A M N (s/t) (fun d => state v b h (rate d*s) t)

lemma drift (v b : Point) (h : Params → Track) (s : ℝ) (d : Bool) (u : 0<t) :
    (state v b h (rate d*s) t).1-(rate d*(s/t)) • v =
      t⁻¹ • off v + Z m 1 v b (off v) h t (rate d*s) := by
  rw [state,X_eq,ExitLine.line,smul_add,smul_add,inv_smul_smul₀ u.ne',smul_smul,
    show t⁻¹*(rate d*s)=rate d*(s/t) by ring]
  rw [add_assoc,add_sub_cancel_left]

lemma intercept (p : Scalene v) (c : TailChart.Branch m v (off v) h) (b : Point)
    (A : Observe) (M N : Five → Observe) (j : Five) (e : 1<s) (f : 1<rate true*s) :
    Tendsto (fun t => ExitWeights.invert wt (sample v b h A M N s t) (some (some (.inl j))))
      (𝓝[>] (0:ℝ)) (𝓝 (limits v b h M N s (.inl j))) := by
  have g : rate false*s=s := one_mul _
  have l := ExitFive.project_limit (ExitFlight.limit c 1 b f) (DoublePanel.observe v true j)
  have r := ExitFive.project_limit (ExitFlight.limit c 1 b (show 1<rate false*s by rwa [g]))
    (DoublePanel.observe v false j)
  apply (l.add r).congr'
  filter_upwards [self_mem_nhdsWithin] with t u
  have a : 0<t := u
  simp only [ExitWeights.invert,wt,pow_zero,one_mul,sample,frame,drift _ _ _ _ _ a,
    map_add,map_smul,smul_eq_mul]
  change _ = t⁻¹ * DoublePanel.observe v true j (off v) + _ +
    (t⁻¹ * DoublePanel.observe v false j (off v) + _)
  rw [eq_neg_of_add_eq_zero_left (DoublePanel.cancel p j : DoublePanel.observe v true j (off v) +
    DoublePanel.observe v false j (off v)=0)]
  simp only [Z,family]
  ring

lemma scale_eq (v b : Point) (h : Params → Track) (A : Observe) (M N : Five → Observe)
    (s t : ℝ) : ExitWeights.invert wt (sample v b h A M N s t) none =
      ExitSensor.scale m 1 v b (off v) h A s t := by
  simp only [ExitWeights.invert,sample,frame,state,show rate false*s=s from one_mul _,
    map_smul,smul_eq_mul,mul_inv,inv_inv,ExitSensor.scale,div_eq_mul_inv]

lemma clock (c : TailChart.Branch m v (off v) h) (u : Dual v (off v) A B)
    (b : Point) (M N : Five → Observe) (e : 1<s) :
    Tendsto (fun t => ExitWeights.invert wt (sample v b h A M N s t) (some none))
      (𝓝[>] (0:ℝ)) (𝓝 s) := by
  have a := ((ExitFive.at_one c u 1 b e).inv₀ one_ne_zero).mul_const s
  rw [inv_one,one_mul] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with t z
  have n := (show 0<t from z).ne'
  simp only [ExitWeights.invert,wt,pow_one,sample,frame,state,show rate false*s=s from one_mul _,
    map_smul,smul_eq_mul,mul_inv,inv_inv]
  field_simp

lemma ratio (x y w t : ℝ) (h : y≠0) :
    (y/x)^4*((t⁻¹*y)⁻¹^4*w)=(t⁻¹*x)⁻¹^4*w := by
  rw [←mul_assoc,←mul_pow,mul_inv,mul_inv]
  congr 2
  rw [div_eq_mul_inv,mul_comm _ y⁻¹,mul_mul_mul_comm,mul_inv_cancel₀ h,one_mul,mul_comm]

lemma response (p : Scalene v) (c : TailChart.Branch m v (off v) h)
    (u : Dual v (off v) A B) (b : Point) (M N : Five → Observe) (d : Bool) :
    ∀ᶠ s in atTop, ∀ j, Tendsto
      (fun t => ExitWeights.invert wt (sample v b h A M N s t) (some (some (.inr (d,j)))))
      (𝓝[>] (0:ℝ)) (𝓝 (limits v b h M N s (.inr (d,j)))) := by
  have l := DoubleAlong.late d
  have z := ExitBundle.approaches_line p one_ne_zero c u 1 b M N
  unfold ExitBoundary.approaches at z
  filter_upwards [l.eventually z,l.eventually (ExitProjected.zero p one_ne_zero c 1 b),
    l.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1] with s y w g e j
  have a := ExitFive.at_one c u 1 b e
  have r := ExitFive.at_one c u 1 b g
  have f := ((r.div a one_ne_zero).pow 4).mul (y.2.2 (some (some j)))
  rw [one_div,inv_one,one_pow,one_mul] at f
  apply f.congr'
  filter_upwards [self_mem_nhdsWithin,r.eventually_ne one_ne_zero] with t n ny
  change (_ / _)^4*ExitPaired.scaled m 1 v b (off v) h A (M j) (N j) (rate d*s) t = _
  rw [←ExitPaired.normalized w _ _ _ (show 0<t from n)]
  simp only [ExitWeights.invert,wt,sample,frame,state,show rate false*s=s from one_mul _,
    map_smul,smul_eq_mul]
  exact ratio _ _ _ _ ny

theorem transfer (p : Scalene v) (c : TailChart.Branch m v (off v) h)
    (u : Dual v (off v) A B) {M N : Five → Observe}
    (z : ExitAlong.free (limits v b h M N)) :
    ExitBoundary.full (sample v b h A M N) := by
  let W := sample v b h A M N
  let V := fun s t i => ExitWeights.invert wt (W s t) (some i)
  have y : ExitBoundary.approaches (ExitSensor.scale m 1 v b (off v) h A) V
      (fun s => Radial.cons s (limits v b h M N s)) := by
    filter_upwards [eventually_gt_atTop 1,(DoubleAlong.late true).eventually (eventually_gt_atTop 1),
      eventually_all.mpr (response p c u b M N)] with s e f l
    refine ⟨(ExitFive.collapse c u 1 b e).1,(ExitFive.collapse c u 1 b e).2,?_⟩
    rintro (_|j)
    · exact clock c u b M N e
    rcases j with j|⟨d,j⟩
    · exact intercept p c b A M N j e f
    exact l d j
  apply ExitWeights.descend wt
  · filter_upwards [eventually_gt_atTop 1] with s e
    simp only [sample,frame,show rate false*s=s from one_mul _]
    exact ExitFive.live c u 1 b A B e
  have eq : (fun s t => ExitWeights.invert wt (W s t)) =
      (fun s t => Radial.cons (ExitSensor.scale m 1 v b (off v) h A s t) (V s t)) := by
    funext s t j
    cases j
    · exact scale_eq _ _ _ _ _ _ _ _
    rfl
  exact eq.symm ▸ ExitBoundary.raise y (ExitBoundary.clock z)

theorem seventeen (p : Scalene v) (w : DoubleBands.Bounds v)
    (c : TailChart.Branch m v (off v) h) (n : ExitTransverse.cut v b≠0) :
    ∃ A M N, ExitBoundary.full (sample v b h A M N) := by
  obtain ⟨M,N,z⟩ := fifteen p w c n
  obtain ⟨A,B,u⟩ := exists_dual p m (one_ne_zero : (1:ℝ)≠0)
  exact ⟨A,M,N,transfer p c u z⟩

end
end Three.DoubleScale
