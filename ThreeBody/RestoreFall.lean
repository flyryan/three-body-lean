module

public import ThreeBody.Incoming

/-! # Full equivalence with the incoming motions of three physical bodies -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

variable {M : Masses} {F : Gaps} {T t : ℝ}

variable {P : Path E} {Q V : Bodies E} {c b : E}

namespace Flight

def positions (M : Masses) (F : Gaps) (c b : E) (T : ℝ) (P : Path E) (s : ℝ) :=
  M.place F (c + s • b) (P.x (T-s),P.y (T-s))

def speeds (M : Masses) (F : Gaps) (b : E) (T : ℝ) (P : Path E) (s : ℝ) :=
  M.place F b (-P.v (T-s),-P.w (T-s))

variable (H : Flight F.frame T P)
include H

lemma lift_newton (h : M.Represents F) (c b : E) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (speeds M F b T P) (M.accel (positions M F c b T P t)) t := by
  have hf := H.flow _ (Reverse.inside ht)
  have hv := Reverse.speed hf.dv
  have hw := Reverse.speed hf.dw
  simp only [Euler.matrix_zero,neg_neg] at hv hw
  let x := P.x (T-t)
  let y := P.y (T-t)
  let A := F.frame.force x y
  have he : M.accel (positions M F c b T P t) = M.place F 0 (-A.X x y,-A.Y x y) := by
    apply M.restore_eq F
    · rw [M.center_place, M.center_accel]
    rw [M.project_place, M.project_accel h,positions,M.project_place]
  rw [he]
  exact M.place_deriv F (hasDerivAt_const t b) (hv.neg.prodMk hw.neg)

theorem lift (h : M.Represents F) (c b : E) :
    Fall M T (positions M F c b T P) (speeds M F b T P) := by
  refine ⟨H.time,?_,?_,?_,?_,?_,fun t ht => H.lift_newton h c b ht⟩
  · have ha : Continuous (fun s : ℝ => c + s • b) := by fun_prop
    have hp := (H.xc.prodMk H.yc).comp (continuous_const.sub continuous_id).continuousOn
      Reverse.interval
    exact (M.place_cont F).comp_continuousOn (ha.continuousOn.prodMk hp)
  · have hp := (H.vl.neg.prodMk_nhds H.wl.neg).comp (Reverse.right T)
    simp only [speeds,sub_zero]
    exact ((M.place_cont F).tendsto (b,-P.v T,-P.w T)).comp
      ((tendsto_const_nhds (x := b)).prodMk_nhds hp)
  · intro s hs
    rw [← F.triangle_iff, positions, M.project_place]
    exact H.rank _ ⟨sub_pos.mpr hs.2, sub_le_self _ hs.1⟩
  · simp [positions,Masses.place,Masses.attach,Gaps.u,Gaps.w,H.x0,H.y0]
  intro s hs
  have hh := H.flow _ (Reverse.inside hs)
  have hd : HasDerivAt (fun t : ℝ => c + t • b) b s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const b).const_add c
  exact M.place_deriv F hd ((Reverse.speed hh.dx).prodMk (Reverse.speed hh.dy))

end Flight

theorem DirectLaunch.restore
    (H : DirectLaunch F.frame (F.project Q).1 (F.project Q).2 T (F.project V))
    (h : M.Represents F) (hb : M.center V = b) : Collapse M Q b T V := by
  obtain ⟨P,A,hx,hy,hv⟩ := H
  refine ⟨hb,_,_,A.lift h (M.center Q) b,?_,?_⟩
  · simp only [Flight.positions,sub_zero,zero_smul,add_zero,hx,hy,Prod.mk.eta,M.restore]
  simp only [Flight.speeds,sub_zero,←hv,←hb,M.restore]

theorem physical_iff (h : M.Represents F) :
    Collapse M Q b T V ↔ M.center V = b ∧
      DirectLaunch F.frame (F.project Q).1 (F.project Q).2 T (F.project V) :=
  ⟨fun H => ⟨H.1,H.project h⟩,fun H => H.2.restore h H.1⟩

theorem DirectLaunch.place {z : E × E}
    (H : DirectLaunch F.frame (F.project Q).1 (F.project Q).2 T z)
    (h : M.Represents F) (b : E) : Collapse M Q b T (M.place F b z) := by
  rw [physical_iff h,M.center_place,M.project_place]
  exact ⟨rfl,H⟩

end ThreeBody
