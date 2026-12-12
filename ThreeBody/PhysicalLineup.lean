module

public import ThreeBody.PhysicalAlignment

/-! # First lineups specified by three labeled side lengths, including zero gaps -/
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

omit [InnerProductSpace ℝ E] in
lemma record_end (T : ℝ) (q : ℝ → Bodies E) : record T q 1 = view (q T) := by
  simp [record]

omit [InnerProductSpace ℝ E] in
lemma record_fraction (q : ℝ → Bodies E) (ht : t ∈ Ioc 0 T) :
    record T q (t/T) = view (q t) := by
  have hT := ht.1.trans_le ht.2
  rw [record,ite_eq_right (not_le.mpr (div_pos ht.1 hT))]
  rcases ht.2.eq_or_lt with h | h
  · subst t
    rw [div_self hT.ne',ite_eq_right (lt_irrefl _)]
  rw [ite_eq_left ((div_lt_one hT).mpr h),mul_div_cancel₀ _ hT.ne']

theorem on_rim {Q : Bodies E} (h : lineup Q) (hp : 0 < sumSq Q) : Equator (view Q) := by
  let P := reduce (fun _ => Q) (fun _ => 0)
  have hi : 0 < P.I 0 := by
    rw [side_sum] at hp
    exact pos_of_mul_pos_right hp (by norm_num)
  have hd : P.detGram 0 = 0 := (read_line _ _ _).mpr h
  have hh := shape_identity hi
  rw [Path.zeta,hd,mul_zero,zero_div,sub_zero] at hh
  rw [←read_shape (fun _ => Q) (fun _ => 0) 0]
  exact hh

theorem Eject.positive (H : Eject U.bodies T q v) (ht : t ∈ Ioc 0 T) :
    0 < sumSq (q t) := by
  rcases ht.2.eq_or_lt with rfl | h
  · have hp := H.normalize.motion.end_positive
    simp only [Path.I,reduce,standard,inv_mul_cancel_left₀ U.rate_pos.ne'] at hp
    rw [side_sum]
    exact mul_pos (by norm_num) hp
  exact sum_pos (H.rank t ⟨ht.1,h⟩)

/-- The endpoint constraint consists just of three side-length ratios.
Requiring a positive sum excludes a triple collision but still allows
each of the three binary pairs. -/
def EndsAt (U : Units) (Q : Bodies E) (f : ℝ → DiskPoint) :=
  ∃ T, ∃ q v : ℝ → Bodies E, Eject U.bodies T q v ∧ lineup (q T) ∧
    sameShape (q T) Q ∧ f = record T q

theorem Alignment.line {Q : Bodies E} (C : Alignment U E)
    (h : lineup Q) (hp : 0 < sumSq Q) :
    ∃! f, EndsAt U Q f := by
  obtain ⟨f,⟨⟨T,q,v,H,hl,rfl⟩,he⟩,hu⟩ := C.boundary _ (on_rim h hp)
  rw [record_end] at he
  refine ⟨_,⟨_,_,_,H,hl,?_,rfl⟩,?_⟩
  · exact (shape_iff (H.positive (right_mem_Ioc.mpr H.time)) hp).mp he
  rintro g ⟨S,Q',V',G,hg,hq,rfl⟩
  apply hu
  refine ⟨⟨_,_,_,G,hg,rfl⟩,?_⟩
  rw [record_end]
  exact (shape_iff (G.positive (right_mem_Ioc.mpr G.time)) hp).mpr hq

theorem planar_line (U : Units) {Q : Bodies (EuclideanSpace ℝ (Fin 2))}
    (h : lineup Q) (hp : 0 < sumSq Q) :
    ∃! f, EndsAt U Q f := (planar U).line h hp

theorem spatial_line (U : Units) {Q : Bodies (EuclideanSpace ℝ (Fin 3))}
    (h : lineup Q) (hp : 0 < sumSq Q) :
    ∃! f, EndsAt U Q f := (spatial U).line h hp

/-- A shared labeled shape at any two positive times up to and including
the first lineups determines both histories and the elapsed fractions. -/
theorem Alignment.cross (C : Alignment U E) {Q V : ℝ → Bodies E} {s : ℝ}
    (H : Eject U.bodies T q v) (h : lineup (q T)) (G : Eject U.bodies S Q V)
    (g : lineup (Q S)) (ht : t ∈ Ioc 0 T) (hs : s ∈ Ioc 0 S) (he : sameShape (q t) (Q s)) :
    record T q = record S Q ∧ t/T = s/S := by
  apply C.disjoint _ _ ⟨_,_,_,H,h,rfl⟩ ⟨_,_,_,G,g,rfl⟩ _
    ⟨div_pos ht.1 H.time,(div_le_one H.time).mpr ht.2⟩ _
    ⟨div_pos hs.1 G.time,(div_le_one G.time).mpr hs.2⟩
  rw [record_fraction _ ht,record_fraction _ hs]
  exact (shape_iff (H.positive ht) (G.positive hs)).mpr he

end Uniform

end ThreeBody
