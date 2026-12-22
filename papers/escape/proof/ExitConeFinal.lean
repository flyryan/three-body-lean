import ExitConeCoordinates

/-! Pass a single phase identity to an open region of the analytic chart. -/
namespace Three.ExitCone
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}


lemma at_symbols {r : State} (e : Apart r.1) (f : MvPolynomial Symbols ℝ) :
    RealPhase.observe r (fromSymbols f)=MvPolynomial.eval (TailPair.scalar r) f := by
  induction f using MvPolynomial.induction_on with
  | C x =>
    have a : fromSymbols (MvPolynomial.C x)=MvPolynomial.C (RealPhase.line x):=
      MvPolynomial.eval₂Hom_C _ _ _
    rw [a,RealPhase.observe,sample_eq e,at_C,value_line,MvPolynomial.eval_C]
  | add f k a b => rw [map_add,map_add,a,b,map_add]
  | mul_X f i a =>
    have x : fromSymbols (MvPolynomial.X i) = symbols i:=MvPolynomial.eval₂Hom_X' _ _ _
    rw [map_mul,map_mul,a,x,←TailPair.scalar_eq e,map_mul,MvPolynomial.eval_X]

lemma apart (a : AnalyticAt ℝ X 0) (p : Apart (X 0)) :
    ∀ᶠ z in 𝓝 (0:XY), 0<z.1 → Apart (raw X Y z).1 := by
  have r (i : Edge) := (dist_an a p i).continuousAt.eventually_ne (p i)
  filter_upwards [r .x, r .y, r .z] with z l w m u
  apply PathForce.apart_smul (inv_ne_zero u.ne')
  intro i
  cases i <;> assumption

lemma positive (t : ℝ) : 0<(LogShear.sample t 0).1 := by
  simp [LogShear.sample,LogShear.slope,Prod.smul_mk,Real.exp_pos]

theorem phase (a : AnalyticAt ℝ X 0) (b : AnalyticAt ℝ Y 0) (p : Apart (X 0))
    (e : ∀ᶠ t in atTop,RealPhase.observe (raw X Y (LogShear.sample t 0)) P=0) :
    ∀ᶠ z in 𝓝 (0:XY), 0<z.1 → RealPhase.observe (raw X Y z) P=0 := by
  obtain ⟨f,rfl⟩ := RealPhase.onto P
  have q:=apart (Y:=Y) a p
  have h₁ : ∀ᶠ t in atTop,MvPolynomial.eval
      (TailPair.scalar (raw X Y (LogShear.sample t 0))) f=0 := by
    filter_upwards [e,(LogShear.near 0).eventually q] with t k j
    rwa [←at_symbols (j (positive t))]
  filter_upwards [spread (polynomial a b p f) h₁,q] with z k j l
  rw [at_symbols (j l)]
  exact k l

end
end Three.ExitCone
