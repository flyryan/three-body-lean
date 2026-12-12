module

public import ThreeBody.PhysicalForces

/-! # Reconstruction from relative position and center of mass -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q R : Bodies E} {z : E × E} {t : ℝ}

namespace Gaps
variable (F : Gaps)

lemma project_cont : Continuous (F.project (E := E)) := by
  unfold project leftGap rightGap x y
  fun_prop

lemma project_deriv {q : ℝ → Bodies E} (h : HasDerivAt q R t) :
    HasDerivAt (fun s => F.project (q s)) (F.project R) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) R.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) R.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) R.2.2 t := h.snd.snd
  have a := h₂.sub h₁
  have b := h₃.sub h₂
  exact ((a.const_smul F.A).add (b.const_smul F.B)).prodMk
    (((b.const_smul F.a).sub (a.const_smul F.b)).const_smul F.d)

lemma project_neg (Q : Bodies E) : F.project (-Q) = -F.project Q := by
  simp only [project,x,y,leftGap,rightGap,Prod.fst_neg,Prod.snd_neg]
  apply Prod.ext <;> simp only [Prod.fst_neg,Prod.snd_neg] <;> module

end Gaps

namespace Masses
variable (M : Masses) (F : Gaps)

/-- The middle body's displacement from the center, plus the chosen center. -/
def middle (c : E) (u w : E) :=
  c + M.total⁻¹ • (M.m₁ • u - M.m₃ • w)

def attach (c u w : E) : Bodies E :=
  (M.middle c u w - u, M.middle c u w, M.middle c u w + w)

def place (c : E) (z : E × E) : Bodies E :=
  M.attach c (F.u z.1 z.2) (F.w z.1 z.2)

lemma attach_gaps (c u w : E) :
    leftGap (M.attach c u w) = u ∧ rightGap (M.attach c u w) = w := by
  simp [leftGap,rightGap,attach]

theorem project_place (c : E) (z : E × E) : F.project (M.place F c z) = z := by
  simp only [place,Gaps.project,(M.attach_gaps _ _ _).1,(M.attach_gaps _ _ _).2,F.xu,F.yu]

theorem center_place (c : E) (z : E × E) : M.center (M.place F c z) = c := by
  have := M.total_pos
  unfold center place attach middle
  match_scalars <;> field_simp <;> unfold total <;> ring

theorem restore (Q : Bodies E) : M.place F (M.center Q) (F.project Q) = Q := by
  have := M.total_pos
  have h : M.middle (M.center Q) (leftGap Q) (rightGap Q) = Q.2.1 := by
    unfold middle center leftGap rightGap
    match_scalars <;> field_simp <;> unfold total <;> ring
  simp only [place,Gaps.project,F.ux,F.wx,attach,h]
  simp [leftGap,rightGap]

theorem restore_eq (h : M.center Q = M.center R) (hp : F.project Q = F.project R) :
    Q = R := by
  calc Q = _ := (M.restore F Q).symm
       _ = _ := by rw [h,hp,M.restore]

lemma place_cont : Continuous (fun u : E × E × E => M.place F u.1 u.2) := by
  unfold place attach middle Gaps.u Gaps.w
  fun_prop

lemma place_deriv {q : ℝ → E × E} {c : ℝ → E} {b : E}
    (h : HasDerivAt c b t) (g : HasDerivAt q z t) :
    HasDerivAt (fun s => M.place F (c s) (q s)) (M.place F b z) t := by
  have g₁ : HasDerivAt (fun s => (q s).1) z.1 t := g.fst
  have g₂ : HasDerivAt (fun s => (q s).2) z.2 t := g.snd
  have a := (g₁.const_smul F.a).add (g₂.const_smul F.l)
  have w := (g₁.const_smul F.b).add (g₂.const_smul F.j)
  have d := h.add (((a.const_smul M.m₁).sub (w.const_smul M.m₃)).const_smul M.total⁻¹)
  exact (d.sub a).prodMk (d.prodMk (d.add w))

end Masses

end ThreeBody
