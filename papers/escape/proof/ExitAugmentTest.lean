import ExitTwoTestsFinal

/-! A common notation for two additional observations on a real limiting trajectory. -/
namespace Three.ExitAugment
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitTable ExitIsolated ExitLink ExitTwoTests
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {e f l : Edge} {P : Diagram} {X Y : Test ℝ}


def Signal (m : Data) (g : ℝ) (v b q : Point) (h : Params→Track) (u : Expr) : Prop :=
  ∃ M N : Observe, ExitGerm.along (fun s=>M (ExitResponse.C m g v b q h s)+
    N (ExitTransverse.cut v (ExitThird.K m g v b q h s)))
    (fun s=>ExitAlphabet.run ExitAlong.idR s (radius v q s) (center v q) u)

def top (m : Data) (g : ℝ) (v q : Point) (l e : Edge) :=
  ExitView.test (table m v q g) (ExitColumn.height v q) (pick m v l) (pick m v e)

theorem rows (p : Scalene v) (m : Data) (n : g≠0)
    (a : e≠l) (d : f≠l) (y : f≠e) :
    spans l (top m g v (offset m v 1) l e) :=
  ExitView.rank (p:=table m v (offset m v 1) g)
    (L:=ExitColumn.height v (offset m v 1)) (M:=pick m v l) (N:=pick m v e)
    a.symm d.symm y.symm
    (by rw [table_a];exact ExitColumn.visible p m one_ne_zero n l)
    (selects p m (offset m v 1) g l) (ExitOff.sum_reading p m one_ne_zero n l)
    (selects p m (offset m v 1) g e) (ExitOff.other p m one_ne_zero n y.symm)

end
end Three.ExitAugment
