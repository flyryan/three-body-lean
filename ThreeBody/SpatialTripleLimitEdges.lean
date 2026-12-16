module

public import ThreeBody.SpatialTripleLimitInverse

/-! # An explicit collision-free region around the contracting triangle -/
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

def Edges (Q : Triple3) (r : ℝ) : Prop :=
  ‖Q.2.1-Q.1‖∈Icc (4*r) (5*r) ∧ ‖Q.2.2-Q.2.1‖∈Icc (4*r) (5*r) ∧
    ‖Q.2.2-Q.1‖∈Icc (4*r) (5*r)

lemma Edges.ordinary (h : Edges Q r) (hr : 0<r) : Sundman.ordinary Q := by
  have h₁ := h.1.1
  have h₂ := h.2.1.1
  have h₃ := h.2.2.1
  rw [norm_sub_rev] at h₃
  exact (ordinary_edges Q).mpr ⟨norm_pos_iff.mp (by linarith only [hr,h₁]),
    norm_pos_iff.mp (by linarith only [hr,h₂]),norm_pos_iff.mp (by linarith only [hr,h₃])⟩

lemma edges_distance {A B : E} (ha : ‖X-A‖≤d) (hb : ‖Y-B‖≤d) :
    ‖X-Y-(A-B)‖≤2*d := by
  rw [show X-Y-(A-B)=X-A-(Y-B) by abel]
  exact (norm_sub_le _ _).trans (by linarith only [ha,hb])

lemma within (hr : 0<r) (he : ‖Y‖=3*√2*r) (h : ‖X-Y‖≤2*(r/10)) :
    ‖X‖∈Icc (4*r) (5*r) := by
  have h₂ : 7/5≤√2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg 2]
  have h₃ : √2≤3/2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hh := abs_le.mp ((abs_norm_sub_norm_le X Y).trans h)
  rw [he] at hh
  constructor
  · linarith only [hh.1,mul_le_mul_of_nonneg_right h₂ hr.le]
  linarith only [hh.2,mul_le_mul_of_nonneg_right h₃ hr.le,hr]

lemma edges (hr : 0<r) (h : ‖Q-r • here‖ ≤ r/10) : Edges Q r := by
  simp only [Prod.norm_def,max_le_iff,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd] at h
  obtain ⟨ha,hb,hc⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := sides
  refine ⟨within hr ?_ (edges_distance hb ha),within hr ?_ (edges_distance hc hb),
    within hr ?_ (edges_distance hc ha)⟩
  all_goals rw [←smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
  · rw [h₁,mul_comm]
  · rw [h₂,mul_comm]
  rw [h₃,mul_comm]

end TripleLimit
end ThreeBody.Space
