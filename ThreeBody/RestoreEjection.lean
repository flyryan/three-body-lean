module

public import ThreeBody.ProjectEjection

/-! # Every normalized history is realized by three Newtonian masses -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform
variable {U : Units} {T S t : ℝ} {q v : ℝ → Bodies E}

variable {P : Path E}

def built (P : Path E) (c b : E) (t : ℝ) :=
  reference.place basis (c+t • b) (P.x t,P.y t)

def builtV (P : Path E) (b : E) (t : ℝ) :=
  reference.place basis b (P.v t,P.w t)

lemma project_built (P : Path E) (c b : E) (t : ℝ) :
    basis.project (built P c b t) = (P.x t,P.y t) :=
  reference.project_place _ _ _

lemma project_builtV (P : Path E) (b : E) (t : ℝ) :
    basis.project (builtV P b t) = (P.v t,P.w t) :=
  reference.project_place _ _ _

lemma view_built (P : Path E) (c b : E) (t : ℝ) :
    view (built P c b t) = P.shape t := by
  rw [view_project,project_built]
  rfl

theorem rebuild (H : FirstHit equal T P) (c b : E) :
    Eject reference T (built P c b) (builtV P b) ∧ lineup (built P c b T) := by
  have hr : reduce (built P c b) (builtV P b) = P := by
    simp only [reduce,project_built,project_builtV]
  refine ⟨⟨H.time,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · simp [built,Masses.place,Masses.attach,Gaps.u,Gaps.w,H.x0,H.y0]
  · have hc : Continuous (fun t : ℝ => c+t • b) := by fun_prop
    exact (reference.place_cont basis).comp_continuousOn
      (hc.continuousOn.prodMk (H.xc.prodMk H.yc))
  · intro s hs
    rw [←read_triangle _ (builtV P b),hr]
    exact H.free s hs
  · intro s hs
    have hc : HasDerivAt (fun t : ℝ => c+t • b) b s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const b).const_add c
    exact reference.place_deriv basis hc ((H.dx s hs).prodMk (H.dy s hs))
  · intro s hs
    let A := equal.force (P.x s) (P.y s)
    have he : reference.accel (built P c b s) = reference.place basis 0
        (-A.X (P.x s) (P.y s),-A.Y (P.x s) (P.y s)) := by
      apply reference.restore_eq basis
      · rw [reference.center_accel,reference.center_place]
      rw [project_accel,project_built,reference.project_place]
    rw [he]
    exact reference.place_deriv basis (hasDerivAt_const s b) ((H.dv s hs).prodMk (H.dw s hs))
  · intro s hs
    rw [energy,project_built,project_builtV]
    change P.energy2 s/2 - equal.V (P.x s) (P.y s) = 0
    rw [H.zero _ hs]
    ring
  rw [←read_line _ (builtV P b),hr]
  exact H.line

theorem observed_iff (U : Units) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → DiskPoint) : Observed U E f ↔ History E f := by
  refine ⟨fun h => h.history,?_⟩
  rintro ⟨T,P,H,rfl⟩
  obtain ⟨A,ha⟩ := rebuild H 0 0
  refine ⟨_,_,_,A.denormalize U,?_,?_⟩
  · simpa only [mul_div_cancel₀ _ U.rate_pos.ne'] using ha
  funext s
  simp only [record,curve,view_built,← mul_assoc,mul_div_cancel₀ _ U.rate_pos.ne']

end Uniform

end ThreeBody
