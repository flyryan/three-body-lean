module

public import ThreeBody.BrakeDistances

/-! # A first lineup at known size and energy determines the release and the entire distance history -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Contact
variable (H : Contact M T q v) (G : Contact M S p w)

include H in
lemma initial_energy (h : M.Represents F) :
    (massColumns F q v).h F.frame 0 = -M.binding (q 0) := by
  rw [(H.column_rest F).binding,M.binding_eq h]
  rfl

include H in
lemma ordinary_energy (ht : t ∈ Ico 0 T) :
    M.energyOf (q t) (v t) = -M.binding (q 0) := by
  obtain ⟨u,hu,K⟩ := H.before ht
  exact K.energy hu

include H G

theorem longer (hm : SameDistances (q T) (p S)) (ht : S < T) :
    -M.binding (p 0) < -M.binding (q 0) := by
  obtain ⟨F,h⟩ := M.exists_euler
  rw [← H.initial_energy h,← G.initial_energy h]
  exact (H.arc h).energy_lt (G.arc h) (H.column_rest F) (G.column_rest F)
    (hm.matching F v w) ht

theorem clock (hm : SameDistances (q T) (p S)) :
    T = S ↔ M.binding (q 0) = M.binding (p 0) := by
  obtain ⟨F,h⟩ := M.exists_euler
  constructor
  · intro ht
    subst S
    have hh := (H.arc h).energy_eq (G.arc h) (H.column_rest F) (G.column_rest F)
      (hm.matching F v w)
    rw [H.initial_energy h,G.initial_energy h] at hh
    exact neg_injective hh
  intro he
  exact (H.arc h).time_eq (G.arc h) (H.column_rest F) (G.column_rest F) (hm.matching F v w)
    (by rw [H.initial_energy h,G.initial_energy h,he])

theorem compare_time (hm : SameDistances (q T) (p S)) :
    S < T ↔ -M.binding (p 0) < -M.binding (q 0) := by
  refine ⟨H.longer G hm,?_⟩
  intro h
  rcases lt_trichotomy S T with ht|ht|ht
  · exact ht
  · rw [(H.clock G hm).mp ht.symm] at h
    exact (lt_irrefl _ h).elim
  exact (h.not_ge (G.longer H hm.symm ht).le).elim

theorem same_clock (hm : SameDistances (q T) (p S)) (ht : T = S) :
    ∀ t ∈ Icc 0 T, SameDistances (q t) (p t) := by
  subst S
  obtain ⟨F,h⟩ := M.exists_euler
  intro t hu
  exact distances_of_columns F _ _ ((H.arc h).lengths (G.arc h)
    (H.column_rest F) (G.column_rest F) (hm.matching F v w) hu)

theorem inverse (hm : SameDistances (q T) (p S))
    (he : M.binding (q 0) = M.binding (p 0)) :
    T = S ∧ ∀ t ∈ Icc 0 T, SameDistances (q t) (p t) := by
  have ht := (H.clock G hm).mpr he
  exact ⟨ht,H.same_clock G hm ht⟩

theorem recover (hm : SameDistances (q T) (p S))
    (he : M.energyOf (q 0) (v 0) = M.energyOf (p 0) (w 0)) :
    T = S ∧ SameDistances (q 0) (p 0) ∧ ∀ t ∈ Icc 0 T, SameDistances (q t) (p t) := by
  rw [H.ordinary_energy (left_mem_Ico.mpr H.time),
    G.ordinary_energy (left_mem_Ico.mpr G.time)] at he
  obtain ⟨ht,hh⟩ := H.inverse G hm (neg_injective he)
  exact ⟨ht,hh _ (left_mem_Icc.mpr H.time.le),hh⟩

end Contact

end ThreeBody.Release
