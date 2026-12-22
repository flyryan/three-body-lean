import ExitNormalFieldEdges

/-! The normal derivative of the primitive on a planar position. -/
namespace Three.ExitNormalField
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


lemma pulse (a : ExitTransverse.cut v q=0) (m : Data) (g : ℝ) :
    ExitTransverse.cut v (ExitImpulse.U m v g q)=0 := by
  have t (i : Edge) : proj v (piece v q i)=0 := by
    rw [piece,map_add,map_smul,map_smul,flat (ExitTransverse.first v),null a,
      smul_zero,smul_zero,add_zero]
  simp only [ExitImpulse.U,tri,map_add,column,t,map_zero,add_zero]

lemma derivative (a : ExitTransverse.cut v q=0) (e : ExitImpulse.regular v q)
    (i : Edge) (Y : Point) :
    proj v (ExitImpulse.diff v q i Y)=
      tilt v q i • ((liftSq v q i)⁻¹ • edgeAt (ExitTransverse.cut v Y) i) := by
  rw [ExitImpulse.combine (e i).ne',delta_apply,impact_apply]
  simp only [map_add,map_smul,map_sub,flat (ExitTransverse.first v),null a,edge v Y,
    smul_zero,zero_add,add_zero,sub_zero]

def field (m : Data) (v : Point) (g : ℝ) (q y : Point) :=
  tri fun i=>act m v g i (tilt v q i • ((liftSq v q i)⁻¹ • edgeAt y i))

lemma project (a : ExitTransverse.cut v q=0) (e : ExitImpulse.regular v q) (m : Data) (g : ℝ) (Y : Point) :
    ExitTransverse.cut v (DU m v g q Y)=field m v g q (ExitTransverse.cut v Y) := by
  rw [ExitImpulse.value]
  simp only [tri,map_add,column,derivative a e,field]

lemma vanishes (a : ExitTransverse.cut v q=0) (e : ExitImpulse.regular v q) (b : ExitTransverse.cut v Y=0)
    (m : Data) (g : ℝ) : ExitTransverse.cut v (DU m v g q Y)=0 := by
  have k (i : Edge) : edgeAt (0:Point) i=0 := (component i).map_zero
  rw [project a e,b]
  simp only [field,tri,k,smul_zero,map_zero,add_zero]

end
end Three.ExitNormalField
