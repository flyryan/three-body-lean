module

public import ThreeBody.BinaryThickness
public import ThreeBody.BrakeOrigin

/-! # A compact set of starting triangles for all binary targets in a positive finite interval -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

open Metric

def pool (D : Band) (E : Type*) [NormedAddCommGroup E] :=
  closedBall (0 : Bodies E) D.width ∩ {Q | D.threshold ≤ areaSq (distances Q)}

omit [InnerProductSpace ℝ E] in
lemma pool_compact [ProperSpace E] (D : Band) : IsCompact (pool D E) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
    (area_cont.comp distances_cont))

lemma pool_triangle {D : Band} (hq : Q ∈ pool D E) : triangle Q := by
  have hi : 0 < areaSq (distances Q) := D.threshold_pos.trans_le hq.2
  rw [area_eq_lengths] at hi
  exact pos_of_mul_pos_right hi (by norm_num)

omit [InnerProductSpace ℝ E] in
lemma norm_at_zero (hq : Q.1 = 0) : ‖Q‖ ≤ ‖distances Q‖ := by
  simp only [distances,leftGap,hq,sub_zero,Prod.norm_def,norm_zero,norm_norm]
  exact max_le (le_trans (norm_nonneg _) (le_max_left _ _))
    (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))

variable [ProperSpace E]

def records (D : Band) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] :=
  (fun Q : Bodies E => (D.M.binding Q,distances (landing D.M Q))) '' pool D E

theorem records_compact (D : Band) : IsCompact (records D E) := by
  apply (pool_compact D).image_of_continuousOn
  intro Q hQ
  have hq := pool_triangle hQ
  exact ((binding_at D.M hq).prodMk
    (distances_cont.continuousAt.comp (landing_continuous D.M hq))).continuousWithinAt

def Reachable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : Masses) (h : ℝ) (s : Triple) :=
  ∃ X : Domain E M h, firstMap X = s

lemma records_reachable {D : Band} {s : Triple} (hs : (D.h,s) ∈ records D E) :
    Reachable E D.M D.h s := by
  obtain ⟨Q,hq,he⟩ := hs
  have hr := pool_triangle hq
  have ha : D.M.binding Q = D.h := congrArg Prod.fst he
  have hb : distances (landing D.M Q) = s := congrArg Prod.snd he
  let X : Domain E D.M D.h := ⟨distances Q,Q,hr,ha,rfl⟩
  exact ⟨X,(firstMap_of hr X rfl).trans hb⟩

theorem reachable_record {D : Band} (hr : r ∈ Icc D.l D.b)
    (hs : Reachable E D.M D.h (r,0,r)) : (D.h,(r,0,r)) ∈ records D E := by
  obtain ⟨X,hX⟩ := hs
  obtain ⟨T,q,v,H,he,h₀,hT⟩ := firstMap_spec X
  have G : EndPair D T q v := ⟨H.toContact,he,r,hr,hT.trans hX⟩
  have hq := H.rank 0 (left_mem_Ico.mpr H.time)
  obtain ⟨A⟩ := axes_of_triangle hq
  have hp : distances (A.render X.val) = distances (q 0) := by
    rw [← h₀];exact distances_eq.mpr (A.actual hq)
  refine ⟨A.render X.val,⟨mem_closedBall_zero_iff.mpr ?_,?_⟩,Prod.ext ?_ ?_⟩
  · apply (norm_at_zero (show (A.render X.val).1 = 0 from rfl)).trans
    rw [hp]
    exact G.diameter (left_mem_Icc.mpr H.time.le)
  · change D.threshold ≤ areaSq (distances (A.render X.val))
    rw [hp]
    exact G.thickness
  · exact ((distances_eq.mp hp).binding D.M).trans he
  exact (firstMap_frame A X).symm.trans hX

end ThreeBody.Release.Binary
