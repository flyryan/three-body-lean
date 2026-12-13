module

public import ThreeBody.BinaryCompact

/-! # Every distance to the third body occurs at a binary first lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

variable [ProperSpace E]

def achieved (D : Band) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] :
    Set (Icc D.l D.b) :=
  {r | Reachable E D.M D.h (r.val,0,r.val)}

theorem achieved_closed (D : Band) : IsClosed (achieved D E) := by
  let f := fun r : Icc D.l D.b => (D.h,(r.val,(0:ℝ),r.val))
  have hf : Continuous f := by unfold f;fun_prop
  have hs : achieved D E = f ⁻¹' records D E := by
    ext r
    exact ⟨reachable_record r.property,records_reachable⟩
  rw [hs]
  exact (records_compact D).isClosed.preimage hf

def pairLine (D : Band) (r : Icc D.l D.b) : lineSet :=
  ⟨(r.val,0,r.val),Or.inl (add_zero _),D.hl.le.trans r.property.1,le_rfl,D.hl.le.trans r.property.1⟩

theorem achieved_open (D : Band) : IsOpen (achieved D E) := by
  have hf : Continuous (pairLine D) :=
    (continuous_subtype_val.prodMk (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have hs : achieved D E = pairLine D ⁻¹' Set.range (lineMap (E := E) (M := D.M) (h := D.h)) := by
    ext r
    exact ⟨fun ⟨X,hX⟩ => ⟨X,Subtype.ext hX⟩,fun ⟨X,hX⟩ => ⟨X,congrArg Subtype.val hX⟩⟩
  rw [hs]
  exact (open_embedding D.M D.h).isOpen_range.preimage hf

theorem propagate (D : Band) {s t : Icc D.l D.b} (hs : s ∈ achieved D E) :
    t ∈ achieved D E := by
  have : PreconnectedSpace (Icc D.l D.b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact isPreconnected_univ.subset_isClopen
    (show IsClopen (achieved D E) from ⟨achieved_closed D,achieved_open D⟩)
    ⟨s,mem_univ _,hs⟩ (mem_univ t)

theorem pair23 (A : Axes E) (M : Masses) (hh : 0 < h) (hr : 0 < r) :
    Reachable E M h (r,0,r) := by
  obtain ⟨δ,hd,hg⟩ := small_binary A M hh
  let a := min (δ/2) r
  have ha : 0 < a := lt_min (half_pos hd) hr
  have hb : a ≤ r := min_le_right _ _
  have hc : a < δ := (min_le_left _ _).trans_lt (half_lt_self hd)
  let D : Band := ⟨M,h,a,r,hh,ha,hr⟩
  have hl : (⟨a,left_mem_Icc.mpr hb⟩ : Icc D.l D.b) ∈ achieved D E :=
    (hg a ⟨ha,hc⟩).2.1.exists
  exact propagate D (t := ⟨r,right_mem_Icc.mpr hb⟩) hl

end ThreeBody.Release.Binary
