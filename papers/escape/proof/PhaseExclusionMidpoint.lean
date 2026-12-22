import PhaseExclusionEqual

/-! The doubled altitude vanishes exactly at a known ratio of the successive gaps. -/
namespace Three.PhaseExclusion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ}


def middle : Edge → ℝ
  | .x => -(1/2)
  | .y => -2
  | .z => 1

theorem zero (q : Point) (t) :
    Axial.H t q=0 ↔ Ruler.y q=middle t • Ruler.x q := by
  constructor
  · intro k
    funext i
    have e:=congrFun k i
    cases t <;> simp only [Axial.H,sides,middle,Ruler.x,Ruler.y,Pi.smul_apply,smul_eq_mul,
      Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at e ⊢
    · linear_combination e/2
    · linear_combination e
    linear_combination -e
  intro k
  funext i
  have e:=congrFun k i
  cases t <;> simp only [Axial.H,sides,middle,Ruler.x,Ruler.y,Pi.smul_apply,smul_eq_mul,
    Pi.add_apply,Pi.sub_apply,Pi.zero_apply] at e ⊢
  · linear_combination 2*e
  · linear_combination e
  linear_combination -e

theorem central (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    Ruler.central m (middle t) := by
  cases t <;> simp only [twin,Axial.left,Axial.right,Jacobi.opposite] at w <;>
    norm_num [Ruler.central,middle,rightForce,leftForce,unitForce,w] <;> ring

theorem midpoint (a : m.Valid r) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (b : Axial.H t r.1.pair=0) (c : Axial.H t r.2.pair=0) : LineLaunch.test m r := by
  have u:=(zero _ _).mp b
  have l:=central w
  exact (LineLaunch.test_iff a).mpr ⟨middle t,u,(zero _ _).mp c,same_force l u⟩

end
end Three.PhaseExclusion
