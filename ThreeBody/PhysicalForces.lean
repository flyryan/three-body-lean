module

public import ThreeBody.ForceFrame

/-! # All three physical accelerations, with no restriction to collinear motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

abbrev Bodies (E : Type*) := E × E × E

def leftGap (Q : Bodies E) := Q.2.1 - Q.1
def rightGap (Q : Bodies E) := Q.2.2 - Q.2.1
def triangle (Q : Bodies E) := independent (leftGap Q) (rightGap Q)

omit [InnerProductSpace ℝ E] in
lemma gap_sum (Q : Bodies E) : leftGap Q + rightGap Q = Q.2.2 - Q.1 := by
  unfold leftGap rightGap
  abel

namespace Gaps
variable (F : Gaps)

def project (Q : Bodies E) : E × E :=
  (F.x (leftGap Q) (rightGap Q), F.y (leftGap Q) (rightGap Q))

lemma triangle_iff (Q : Bodies E) :
    independent (F.project Q).1 (F.project Q).2 ↔ triangle Q :=
  F.xy_rank _ _

lemma dual :
    F.p*F.l+F.s*(F.l+F.j) = -F.d*F.b ∧
    F.q*F.j+F.s*(F.l+F.j) = F.d*F.a := by
  have := F.dpos
  unfold l j A B
  constructor <;> field_simp <;> rw [F.dsq] <;> ring

end Gaps

namespace Masses
variable (M : Masses) {F : Gaps}

def center (Q : Bodies E) :=
  M.total⁻¹ • (M.m₁ • Q.1 + M.m₂ • Q.2.1 + M.m₃ • Q.2.2)

/-- Newtonian acceleration of each labeled body. In the applications below
the three pair distances are positive everywhere on the open time interval. -/
def accel (Q : Bodies E) : Bodies E :=
  (M.G • (M.m₂ • pull (Q.2.1-Q.1) + M.m₃ • pull (Q.2.2-Q.1)),
   M.G • (M.m₃ • pull (Q.2.2-Q.2.1) - M.m₁ • pull (Q.2.1-Q.1)),
   M.G • (-(M.m₁ • pull (Q.2.2-Q.1)) - M.m₂ • pull (Q.2.2-Q.2.1)))

theorem center_accel (Q : Bodies E) : M.center (M.accel Q) = 0 := by
  unfold center accel
  module

lemma forces (h : M.Represents F) (Q : Bodies E) (a b : ℝ) :
    (F.p*a+F.s*(a+b)) • leftGap (M.accel Q) +
    (F.q*b+F.s*(a+b)) • rightGap (M.accel Q) =
    - F.forces a b (leftGap Q) (rightGap Q) := by
  obtain ⟨hp,hq,hs,hk⟩ := h
  rw [Gaps.forces,gap_sum,hp,hq,hs,hk]
  have := M.total_pos
  unfold leftGap rightGap accel
  match_scalars <;> field_simp <;> unfold total <;> ring

theorem project_accel (h : M.Represents F) (Q : Bodies E) :
    F.project (M.accel Q) =
    (-(F.frame.force (F.project Q).1 (F.project Q).2).X (F.project Q).1 (F.project Q).2,
     -(F.frame.force (F.project Q).1 (F.project Q).2).Y (F.project Q).1 (F.project Q).2) := by
  simp only [Gaps.project, F.resolved_x,F.resolved_y,F.ux,F.wx]
  refine Prod.ext (M.forces h Q F.a F.b) ?_
  change F.y _ _ = -F.forces F.l F.j _ _
  rw [← M.forces h,F.dual.1,F.dual.2,Gaps.y]
  module

end Masses

end ThreeBody
