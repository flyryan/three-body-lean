import ExitTransverseFinal

/-! Project the three edge contributions before summing the forces. -/
namespace Three.ExitNormalField
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


def proj (v : Point) : V ℝ →ₗ[ℝ] V ℝ where
  toFun y:= y-SpanSpace.mirror (pole v) y
  map_add' x y := by rw [SpanSpace.mirror_add];abel
  map_smul' a y := by rw [SpanSpace.mirror_smul,smul_sub];rfl

lemma edge (v Y : Point) (i : Edge) :
    proj v (edgeAt Y i)=edgeAt (ExitTransverse.cut v Y) i := by
  change edgeAt Y i-SpanSpace.mirror (pole v) (edgeAt Y i) =
    edgeAt (Y-ExitMirror.turn (pole v) Y) i
  have r (a b : Point) : edgeAt (a-b) i=edgeAt a i-edgeAt b i :=
    (component i).map_sub a b
  rw [r,ExitMirror.edge]

lemma flat (a : ExitTransverse.cut v q=0) (i : Edge) : proj v (edgeAt q i)=0 := by
  rw [edge,a]
  exact (component i).map_zero

lemma column (m : Data) (v : Point) (g : ℝ) (i : Edge) (x : V ℝ) :
    ExitTransverse.cut v (act m v g i x)=act m v g i (proj v x) := by
  change act m v g i x-ExitMirror.turn (pole v) (act m v g i x)=
    act m v g i (x-SpanSpace.mirror (pole v) x)
  rw [ExitMirror.column,ExitNormal.fixed,map_sub]

lemma null (a : ExitTransverse.cut v q=0) (i : Edge) : proj v (beta v q i)=0 := by
  rw [beta,impact_apply,map_smul,map_sub,map_smul,flat a,flat (ExitTransverse.first v),smul_zero,
    sub_zero,smul_zero]

end
end Three.ExitNormalField
