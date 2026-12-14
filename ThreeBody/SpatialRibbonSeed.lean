module

public import ThreeBody.SpatialRibbonTable
public import ThreeBody.SpatialFamilyLaw

/-! # Real starting positions and speeds of the seven-encounter family -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

/-- The same initial positions for every value of x, with starting
velocities multiplied by 2*x. Each group of nine input errors contributes
at most twice the coordinate radius to the maximum of the three norms. -/
def seed (m : ℕ) (r : ℚ) : Anchor :=
  let z : Local.Coeff := []
  let N := (units m : ℤ)
  let q : Lines := (([N],[3*N],z),([-2*N],[-N],z),([N],[-N],z))
  let v : Lines := (([0,4],z,[0,4000]),([0,-3],z,[0,-8000]),(z,z,[0,4000]))
  ⟨[],q,v,[2000000],2*r,2*r⟩

def settings (m : ℕ) (r : ℚ) : Setup :=
  ⟨units m,Family.gravityLaw,7*r,1/128⟩

lemma units_pos (hm : 0 < m) : 0 < units m := Nat.mul_pos hm (by norm_num)

lemma origin (m : ℕ) (r : ℚ) (x : ℝ) : (seed m r).time (units m) x = 0 := by
  simp [seed,Anchor.time,timeValue,Local.ev]

lemma initial (hm : 0 < m) (r : ℚ) (x : ℝ) :
    (seed m r).point (units m) x = Seven.initial := by
  have hu : (units m:ℝ) ≠ 0 := by exact_mod_cast (units_pos hm).ne'
  ext i <;> fin_cases i <;>
    norm_num [seed,Anchor.point,curve,lines,vec,raw,Local.ev,Seven.initial,
      Seven.vector,Prod.smul_mk,hu] <;> field_simp

lemma speed (m : ℕ) (r : ℚ) (x : ℝ) :
    (seed m r).rate x = Seven.velocities (2*x) := by
  ext i <;> fin_cases i <;>
    norm_num [seed,Anchor.rate,lines,vec,raw,Local.ev,Seven.velocities,
      Seven.vector,Prod.smul_mk] <;> ring

end ThreeBody.Space.Newton.Ribbon.SevenRun
