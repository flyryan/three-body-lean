import ExitFamilyCharts

/-! Normalize the force remainder twice and compute its ordinary time derivative. -/
namespace Three.ExitFamily
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {R : ℝ→Point}


def gap (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  W m g v b q h t s - ExitImpulse.U m v g (X m g v b q h t s)

def divided (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  t⁻¹ • gap m g v b q h t s

def integrand (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  -(ExitImpulse.DU m v g (X m g v b q h t s) (W m g v b q h t s))

theorem remove :
    ExitDirection.remainder m v g t (X m g v b q h t s) (Y m g v b q h t s) =
    t • gap m g v b q h t s := by
  rw [ExitDirection.remainder,Y_eq,add_sub_cancel_left,gap,smul_sub]

theorem ordinary (p : Scalene v) (a : 1<s) (n : t≠0)
    (f : Sol m (g*t) v (q+t • b) (family h g v b q t))
    (e : ExitImpulse.regular v (X m g v b q h t s)) :
    HasDerivAt (divided m g v b q h t) (integrand m g v b q h t s) s := by
  have k : -3<s-4 := by linarith
  have r:=(hasDerivAt_id' s).sub_const 4
  have z:= (TailFlight.first m (g*t) v (q+t • b) (family h g v b q t) k).scomp_of_eq s r rfl
  have u:= (TailFlight.second f k).scomp_of_eq s r rfl
  rw [one_smul] at z u
  have z' : HasDerivAt (X m g v b q h t) (Y m g v b q h t s) s := z
  have u' : HasDerivAt (Y m g v b q h t) ((g*t) • PathForce.A m (X m g v b q h t s)) s := u
  have c:=((ExitDirection.cancel p e z' u').const_smul t⁻¹).const_smul t⁻¹
  simp only [remove,smul_neg,inv_smul_smul₀ n] at c
  rw [Y_eq,add_sub_cancel_left,map_smul,inv_smul_smul₀ n] at c
  convert! c using 1
  funext x
  simp only [divided,Pi.smul_apply,inv_smul_smul₀ n]

end
end Three.ExitFamily
