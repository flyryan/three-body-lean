import DoubleDimension

/-! The same two local variables serve both dates. Dilation adds a
linear shear to the second variable; it does not reset the clock. -/
namespace Three.DoubleShear
noncomputable section
open RealPhase TailChart TailPair ExitCone ExitInput DoubleClock DoubleCode
open Outward.Example Filter Topology
variable {v b : Point} {u : Params → Track} {s t : ℝ}

def shift (d : Bool) (z : XY) : XY :=
  (z.1/rate d,(z.2+z.1*Real.log (rate d))/rate d)

lemma at_address (d : Bool) (e : 0<s) (δ t : ℝ) :
    shift d (address 1 δ s t) = address 1 δ (rate d*s) t := by
  have a := (DoubleClock.pos d).ne'
  simp only [shift,address,Real.log_mul a e.ne',Prod.mk.injEq]
  constructor <;> field_simp
  ring

def view (v b : Point) (u : Params → Track) (z : XY) (d : Bool) :=
  ExitClock.chart m 1 v b u 1 (shift d z)

lemma cleared (c : TailChart.Branch m v 0 u) (p : Apart v) (b : Point)
    (j : Sampled.Var 2) : Cleared (fun z => mark z.1⁻¹ (view v b u z) j) := by
  rcases j with _|⟨i,j⟩
  · exact ⟨1,fun _=>1,analyticAt_const,fun z h=>by simp [mark,h.ne']⟩
  let d := slot i
  have l : AnalyticAt ℝ (shift d) 0 := by
    unfold shift
    simp only [div_eq_mul_inv]
    exact (analyticAt_fst.mul analyticAt_const).prod
      ((analyticAt_snd.add (analyticAt_fst.mul analyticAt_const)).mul analyticAt_const)
  have o : shift d 0=0 := by simp [shift]
  let X := fun z => rate d • ExitLog.value m 1 v b u (shift d z)
  let Y := ExitClock.speed m 1 v b u ∘ shift d
  have a : AnalyticAt ℝ X 0 :=
    (show AnalyticAt ℝ (fun _ : XY => rate d) 0 from analyticAt_const).smul
      ((ExitLog.regular c 1 b).comp_of_eq l o)
  have y : AnalyticAt ℝ Y 0 := (ExitClock.analytic c p 1 b).comp_of_eq l o
  have q : Apart (X 0) := by
    rw [show X 0=rate d • v by simp [X,o,ExitClock.origin c]]
    exact PathForce.apart_smul (DoubleClock.pos d).ne' p
  have eq (z : XY) : view v b u z d=raw X Y z := by
    simp only [view,ExitClock.chart,ExitCone.raw,X,Y,Function.comp_apply,one_smul,smul_smul]
    rw [show (shift d z).1⁻¹=z.1⁻¹*rate d by
      simp only [shift,div_eq_mul_inv,mul_inv,inv_inv]]
  change Cleared (fun z => scalar (view v b u z d) j)
  simp_rw [eq]
  exact component a y q j

theorem sector (c : TailChart.Branch m v 0 u) (p : Apart v) {f : Code}
    (l : ∀ᶠ t in atTop, point (Real.exp t) (view v b u (LogShear.sample t 0)) f=0) :
    ∀ᶠ z in 𝓝 (0:XY),0<z.1 → point z.1⁻¹ (view v b u z) f=0 := by
  apply spread
  · clear l
    induction f using MvPolynomial.induction_on with
    | C x => simp only [point,MvPolynomial.eval_C];exact ExitCone.ordinary analyticAt_const
    | add a k x y => simp only [map_add];exact x.add y
    | mul_X a j x =>
      simp only [map_mul,point,MvPolynomial.eval_X]
      exact x.mul (cleared c p b j)
  filter_upwards [l] with t e
  rwa [show (LogShear.sample t 0).1⁻¹=Real.exp t by
    rw [←ExitInput.ordinary 1];simp [address]]

end
end Three.DoubleShear
