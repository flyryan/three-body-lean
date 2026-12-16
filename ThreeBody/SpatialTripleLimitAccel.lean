module

public import ThreeBody.SpatialTripleLimitEdges

/-! # Velocity control from displacement during a close approach -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable {X Y : E} {r d : ℝ}

lemma edge_force {A B : E} (hr : 0<r) (ha : ‖X-A‖≤d) (hb : ‖Y-B‖≤d)
    (hx : 4*r≤‖X-Y‖) (hy : 4*r≤‖A-B‖) :
    ‖pull (X-Y)-pull (A-B)‖≤ d/(16*r^3) := by
  refine (force (by positivity) hx hy).trans ?_
  refine (mul_le_mul_of_nonneg_left (edges_distance ha hb) (by positivity)).trans ?_
  exact le_of_eq (by field_simp;ring)

lemma Edges.field (hq : Edges Q r) (hv : Edges V r) (hg : 0<G) (hr : 0<r)
    (h : ‖Q-V‖≤d) : ‖(masses G hg).accel Q-(masses G hg).accel V‖≤G*d/(8*r^3) := by
  simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub] at h
  obtain ⟨ha,hb,hc⟩ := h
  have hu := edge_force hr hb ha hq.1.1 hv.1.1
  have hw := edge_force hr hc hb hq.2.1.1 hv.2.1.1
  have hx := edge_force hr hc ha hq.2.2.1 hv.2.2.1
  have ht (X : E) (h : ‖X‖ ≤ d/(16*r^3)+d/(16*r^3)) : ‖G • X‖ ≤ G*d/(8*r^3) := by
    rw [norm_smul,Real.norm_of_nonneg hg.le]
    exact (mul_le_mul_of_nonneg_left h hg.le).trans (le_of_eq (by field_simp;ring))
  simp only [Masses.accel,masses,one_smul,Prod.norm_def,max_le_iff,
    Prod.fst_sub,Prod.snd_sub,←smul_sub]
  refine ⟨ht _ ?_,ht _ ?_,ht _ ?_⟩
  · rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hu hx)
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add hw hu)
  rw [sub_sub_sub_comm,neg_sub_neg,norm_sub_rev]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_sub_rev (pull (V.2.2-V.1))]
  exact add_le_add hw hx

theorem field_bound (hg : 0<G) (hr : 0<r) (h : ‖Q-r • here‖≤d) (hd : d≤r/10) :
    ‖(masses G hg).accel Q-(masses G hg).accel (r • here)‖≤G*d/(8*r^3) :=
  (edges hr (h.trans hd)).field (edges hr (by rw [sub_self,norm_zero]; positivity)) hg hr h

end TripleLimit
end ThreeBody.Space
