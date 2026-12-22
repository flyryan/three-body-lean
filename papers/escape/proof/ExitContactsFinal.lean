import ExitContactsRows

/-! No extra signed height hypotheses are needed on physical scalene triangles. -/
namespace Three.ExitContacts
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {P : Diagram}


theorem physical (p : Scalene v) (m : Data) (w : g≠0)
    (o : isolated l (center v (offset m v 1)))
    (a : e≠l) (b : f≠l) (c : f≠e) :
    Geometry (chart m v g) l e f := by
  by_cases z : different (chart m v g) e f
  · exact Or.inl z
  have r : center v (offset m v 1) e=center v (offset m v 1) f :=
    not_not.mp (fun k=>z (Or.inl k))
  have u : alt m v e^2=alt m v f^2:=not_not.mp (fun k=>z (Or.inr k))
  obtain ⟨d,k⟩:=closure p m g a b c r
  have q : (chart m v g).step e l≠0 := sub_ne_zero.mpr (o e a)
  have n:=(p.positive l).ne'
  have t:=live p m e
  have y:=opposite q n d u
  let B:=alt m v l/alt m v e
  let H:=(chart m v g).step e l/alt m v e
  have hb : alt m v l=alt m v e*B:=(mul_div_cancel₀ _ t).symm
  have hh : (chart m v g).step e l=alt m v e*H:=(mul_div_cancel₀ _ t).symm
  rw [y,hh] at d
  rw [y,hb] at k
  obtain ⟨r₁,r₂⟩:=gram v a b c
  obtain ⟨c₁,q₁,c₂,q₂,x₁,x₂⟩:=relations n t r₁ r₂ d k (det p e l) (det p f l)
  exact Or.inr ⟨B,H,⟨r,y⟩,hb,hh,by simpa only [ExitSpinWeights.chart,ExitSpinPlane.square] using n,sum_ne p m w a b c y,
    by simpa only [ExitSpinWeights.chart,ExitSpinPlane.square] using c₁,
    by simpa only [ExitSpinWeights.chart,ExitSpinPlane.square] using q₁,
    by simpa only [ExitSpinWeights.chart,ExitSpinPlane.square] using c₂,
    by simpa only [ExitSpinWeights.chart,ExitSpinPlane.square] using q₂,
    by simpa only [ExitSpinWeights.chart,ExitSpinPlane.square] using x₁,
    by simpa only [ExitSpinWeights.chart,ExitSpinPlane.square] using x₂⟩

end
end Three.ExitContacts
