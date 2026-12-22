import ExitTransversePush

/-! Only the original offset contributes to the normal part of the first position variation. -/
namespace Three.ExitTransverse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


lemma path (p : TailChart.Free v q) (a : cut v q=0) (m : Data) :
    ExitMirror.reflect (pole v) (R m v (TailChart.drive m 0 v q)) =
      R m v (TailChart.drive m 0 v q) := by
  rw [← ExitMirror.rem (pole v) p.away (p.safe m) (ExitFlight.solution p m).at_zero,
    invariant a,ExitNormal.fixed]

theorem position (p : TailChart.Free v q) (a : cut v q=0)
    (m : Data) (g : ℝ) (b : Point) (e : 1<s) :
    cut v (ExitFlight.change m g v b (TailChart.drive m 0 v q) s)=cut v b := by
  have i : -3<s-4:=by linarith
  have z (H : Track) (j : ExitMirror.reflect (pole v) H=H) :
      cut v (TailFlight.tail H (s-4))=0 := by
    have k:=ExitMirror.area (pole v) H (spot (s-4))
    have l:=ExitMirror.moment (pole v) H (spot (s-4))
    rw [j,spot_value i] at k l
    rw [zero,TailFlight.tail,map_sub,map_smul,←k,←l]
  simp only [ExitFlight.change,TailFlight.pos,map_sub,map_add,map_smul,force,first,
    z _ (path p a m),smul_zero,zero_add,add_zero,sub_zero]

theorem base (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) (e : 1<s) :
    cut v (Z m g v b (offset m v δ) h 0 s)=cut v b := by
  rw [Z,start c]
  exact position (ExitFlight.safe p m d) (offset_zero _ _ _) m g b e

end
end Three.ExitTransverse
