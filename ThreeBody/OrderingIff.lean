module

public import ThreeBody.DropOrder
public import ThreeBody.DropFamilies

/-! # Exactly when does release from rest preserve every strict side order?

We test on any closed ordinary segment that stays noncollinear.
This statement does not require a first alignment to exist.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Release
open ThreeBody.Uniform
open Scalene (Plane)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E} {T t : ℝ} {q v : ℝ → Bodies E}

/-- The three unordered comparisons, using squared lengths. A positive
product means that the same member of the pair is longer at both times. -/
def SameOrder (X Y : Bodies E) :=
  0 < gap X*gap Y ∧
  0 < (d23 X-d12 X)*(d23 Y-d12 Y) ∧
  0 < (d13 X-d23 X)*(d13 Y-d23 Y)

def KeepsArms (M : Masses) := ∀ (T : ℝ) (q v : ℝ → Bodies Plane),
  Drop M T q v → scalene (q 0) → 0 < gap (q 0)*gap (q T)

def KeepsOrder (M : Masses) := ∀ (T : ℝ) (q v : ℝ → Bodies Plane),
  Drop M T q v → scalene (q 0) → ∀ t ∈ Icc 0 T, SameOrder (q 0) (q t)

omit [InnerProductSpace ℝ E] in
lemma cycle_sides (Q : Bodies E) :
    d12 (Relabel.cycle Q) = d23 Q ∧ d23 (Relabel.cycle Q) = d13 Q ∧
    d13 (Relabel.cycle Q) = d12 Q := by
  unfold Relabel.cycle d12 d13 d23
  simp only [norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1,and_self]

omit [InnerProductSpace ℝ E] in
lemma cycle_scalene (h : scalene Q) : scalene (Relabel.cycle Q) := by
  obtain ⟨a,b,c⟩ := cycle_sides Q
  rw [scalene,a,b,c]
  exact ⟨h.2.1.symm,h.2.2.symm,h.1⟩

omit [InnerProductSpace ℝ E] in
lemma gap_cycle (Q : Bodies E) : gap (Relabel.cycle Q) = d23 Q-d12 Q := by
  rw [gap,(cycle_sides Q).1,(cycle_sides Q).2.2]

omit [InnerProductSpace ℝ E] in
lemma gap_twice (Q : Bodies E) : gap (Relabel.cycle (Relabel.cycle Q)) = d13 Q-d23 Q := by
  rw [gap_cycle,(cycle_sides Q).2.1,(cycle_sides Q).1]

/-- The positive direction holds also in higher-dimensional spaces. -/
theorem Drop.same_order (H : Drop M T q v) (he : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (h : scalene (q 0)) (ht : t ∈ Icc 0 T) : SameOrder (q 0) (q t) := by
  have h₀ := H.order_product he.2 (sub_ne_zero.mpr h.1) ht
  have h₁ := H.cycle.order_product (he.1.trans he.2).symm
    (sub_ne_zero.mpr (cycle_scalene h).1) ht
  have h₂ := H.cycle.cycle.order_product he.1
    (sub_ne_zero.mpr (cycle_scalene (cycle_scalene h)).1) ht
  rw [gap_cycle,gap_cycle] at h₁
  rw [gap_twice,gap_twice] at h₂
  exact ⟨h₀,h₁,h₂⟩

theorem keeps_arms_iff (M : Masses) : KeepsArms M ↔ M.m₂ = M.m₃ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨T,_,X,_,r⟩ := shortest_pair hn zero_lt_one (univ_mem : univ ∈ 𝓝 _)
    obtain ⟨q,v,_,H,hs,_,hr⟩ := r.separated
    exact hr.not_ge (h T q v H hs).le
  exact fun hm _ _ _ H hs => H.order_product hm (sub_ne_zero.mpr hs.1)
    (right_mem_Icc.mpr H.time.le)

/-- Equal masses are necessary and sufficient for preservation of all
strict side comparisons for every scalene Newtonian release. -/
theorem keeps_order_iff (M : Masses) :
    KeepsOrder M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  constructor
  · intro h
    have h₁ : KeepsArms M :=
      fun _ _ _ H hs => (h _ _ _ H hs _ (right_mem_Icc.mpr H.time.le)).1
    have h₂ : KeepsArms (Relabel.next M) := by
      intro T q v H hs
      have hh := (h T _ _ H.cycle.cycle (cycle_scalene (cycle_scalene hs)) T
        (right_mem_Icc.mpr H.time.le)).2.1
      rw [← gap_cycle,← gap_cycle] at hh
      exact hh
    have ha : M.m₂ = M.m₃ := (keeps_arms_iff M).mp h₁
    have hb : M.m₃ = M.m₁ := (keeps_arms_iff (Relabel.next M)).mp h₂
    exact ⟨(ha.trans hb).symm,ha⟩
  exact fun hm _ _ _ H hs _ ht => H.same_order hm hs ht

end ThreeBody.Release
