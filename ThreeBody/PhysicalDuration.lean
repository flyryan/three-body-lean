module

public import ThreeBody.LongSpeed
public import ThreeBody.PhysicalLaunch

/-! # Testing expansion from the masses, triangle and delay -/
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mass factor times four times the squared triangle area. -/
def Masses.areaGram (M : Masses) (Q : Bodies E) :=
  M.m₁*M.m₂*M.m₃/M.total *
    (‖leftGap Q‖^2*‖rightGap Q‖^2 - ⟪leftGap Q,rightGap Q⟫^2)

lemma Gaps.area_formula (F : Gaps) (u w : E) :
    ‖F.x u w‖^2*‖F.y u w‖^2 - ⟪F.x u w,F.y u w⟫^2 =
    F.d^2 * (‖u‖^2*‖w‖^2-⟪u,w⟫^2) := by
  calc
    _ = (F.A*F.a + F.B*F.b)^2 * F.d^2 * (‖u‖^2*‖w‖^2-⟪u,w⟫^2) := by
      simp only [x,y,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm u w]
      ring
    _ = _ := by rw [F.normal,one_pow,one_mul]

lemma Masses.area_formula (M : Masses) {F : Gaps} (h : M.Represents F) (Q : Bodies E) :
    ‖(F.project Q).1‖^2 * ‖(F.project Q).2‖^2 -
      ⟪(F.project Q).1,(F.project Q).2⟫^2 = M.areaGram Q := by
  simp only [Gaps.project,F.area_formula,F.dsq,h.1,h.2.1,h.2.2.1,areaGram]
  have ht := M.total_pos
  congr 1
  field_simp
  unfold total
  ring

/-- If the launch starts by shrinking or instantaneously keeping the
same size, the time and kinetic energy obey this input-only bound. -/
theorem Collapse.delay_bound {T : ℝ} {M : Masses} {Q V : Bodies E} {b : E}
    (H : Collapse M Q b T V) (hd : 0 ≤ M.inward Q V) :
    T^2*M.spread V ≤ M.spread Q + M.spread Q^3/M.areaGram Q := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨P,G,hx,hy,hv⟩ := H.project h
  rw [M.inward_eq h,hv,(launch_values (D := F.frame) hx hy).2] at hd
  have h₁ := G.speed_bound hd
  rw [Path.detGram,Path.I,hx,hy,M.area_formula h,← M.spread_eq h] at h₁
  rw [M.spread_eq h V,hv]
  simpa only [Path.energy2,norm_neg] using h₁

end ThreeBody
