import OpenRayFinal

/-! The second remainder along the actual one-parameter family. -/
namespace Three.OpenResponse
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple OpenImpulse OpenDirection Filter Topology OpenRegular TailKernel TailChart TailFlight OpenRay ExitFlight ExitFamily ExitExchange ExitParameters
variable {v q w : Point} {m : Data} {i : Edge} {s t d g : ℝ} {H : Track} {h : Params → Track} {b : Point}


def remainder (m : Data) (v : Point) (g t : ℝ) (Q P : Point) :=
  (P-v)-t • U m v g Q

theorem cancel (p : Apart v) {Q P : ℝ → Point} (e : Ahead v (Q s))
    (a : HasDerivAt Q (P s) s)
    (b : HasDerivAt P ((g*t) • PathForce.A m (Q s)) s) :
    HasDerivAt (fun z => remainder m v g t (Q z) (P z))
      (-(t • DU m v g (Q s) (P s-v))) s := by
  have h := (b.sub_const v).sub ((OpenImpulse.derivative p e a m g).const_smul t)
  rw [map_sub,OpenDirection.force p e,smul_sub,neg_sub,smul_smul,mul_comm t g]
  exact h

def gap (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  W m g v b q h t s - OpenImpulse.U m v g (X m g v b q h t s)

def divided (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  t⁻¹ • gap m g v b q h t s

def integrand (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (t s : ℝ) :=
  -(OpenImpulse.DU m v g (X m g v b q h t s) (W m g v b q h t s))

theorem remove :
    remainder m v g t (X m g v b q h t s) (Y m g v b q h t s) =
    t • gap m g v b q h t s := by
  rw [remainder,Y_eq,add_sub_cancel_left,gap,smul_sub]

theorem ordinary (p : Apart v) (a : 1<s) (n : t≠0)
    (f : Sol m (g*t) v (q+t • b) (family h g v b q t))
    (e : Ahead v (X m g v b q h t s)) :
    HasDerivAt (divided m g v b q h t) (integrand m g v b q h t s) s := by
  have k : -3<s-4 := by linarith
  have r:=(hasDerivAt_id' s).sub_const 4
  have z:= (TailFlight.first m (g*t) v (q+t • b) (family h g v b q t) k).scomp_of_eq s r rfl
  have u:= (TailFlight.second f k).scomp_of_eq s r rfl
  rw [one_smul] at z u
  have z' : HasDerivAt (X m g v b q h t) (Y m g v b q h t s) s := z
  have u' : HasDerivAt (Y m g v b q h t) ((g*t) • PathForce.A m (X m g v b q h t s)) s := u
  have c:=((cancel p e z' u').const_smul t⁻¹).const_smul t⁻¹
  simp only [remove,smul_neg,inv_smul_smul₀ n] at c
  rw [Y_eq,add_sub_cancel_left,map_smul,inv_smul_smul₀ n] at c
  convert! c using 1
  funext x
  simp only [divided,Pi.smul_apply,inv_smul_smul₀ n]

end
end Three.OpenResponse
