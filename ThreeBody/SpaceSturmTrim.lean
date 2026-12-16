module

public import ThreeBody.SpaceSturmRow

/-! # Correct degree and leading coefficient after trimming. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Row

structure Clean (p : Row) : Prop where
  nonzero : realize p ≠ 0
  degree : p.length = (realize p).natDegree+1
  lead : (tip p : ℝ) = (realize p).leadingCoeff

lemma Clean.cons {p : Row} (h : Clean p) (a : ℚ) : Clean (a::p) := by
  have hh := h.nonzero
  have hp : p≠[] := by intro he; apply hh; rw [he]; rfl
  have htip : tip (a::p)=tip p := by cases p with | nil => contradiction | cons => rfl
  have h₀ : (C (a:ℝ)).degree<(X*realize p).degree :=
    degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_X_mul hh]; omega))
  have hc : (realize (a::p)).leadingCoeff=(realize p).leadingCoeff := by
    rw [realize,leadingCoeff_add_of_degree_lt' h₀,leadingCoeff_mul,leadingCoeff_X,one_mul]
  refine ⟨leadingCoeff_ne_zero.mp (by rw [hc]; exact leadingCoeff_ne_zero.mpr hh),?_,?_⟩
  · rw [List.length_cons,h.degree,realize,natDegree_add_eq_left_of_degree_lt h₀,
      natDegree_X_mul hh]
  rw [htip,h.lead,hc]

lemma clean (p : Row) : trim p=[] ∨ Clean (trim p) := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    rw [trim]
    rcases ih with e|h
    · rw [e]
      dsimp only
      split
      · exact Or.inl rfl
      right
      rename_i h
      have ha : (a:ℝ) ≠ 0 := by exact_mod_cast h
      constructor <;> simp [tip,realize,ha]
    right
    cases he : trim p with
    | nil =>
      have hn := h.nonzero
      rw [he] at hn
      exact (hn rfl).elim
    | cons b q => rw [he] at h; exact h.cons a

lemma trim_iff (p : Row) : trim p=[] ↔ realize p=0 := by
  rw [←trim_ok]
  exact ⟨fun h => by rw [h]; rfl, fun h => (clean p).resolve_right (fun k => k.nonzero h)⟩

lemma lead_trim (p : Row) : (tip (trim p) : ℝ)=(realize p).leadingCoeff := by
  rw [←trim_ok]
  rcases clean p with h|h
  · simp [h,tip,realize]
  exact h.lead

lemma size_trim {p : Row} (hp : realize p≠0) : (trim p).length=(realize p).natDegree+1 := by
  have h := (clean p).resolve_left (mt (trim_iff p).mp hp)
  exact h.degree.trans (by rw [trim_ok])

lemma desc {p q : Row} (h : (realize p).degree < (realize q).degree) :
    (trim p).length < (trim q).length := by
  have hq : realize q≠0 := ne_zero_of_degree_gt h
  rw [size_trim hq]
  by_cases hp : realize p=0
  · simp [(trim_iff p).mpr hp]
  rw [size_trim hp]
  exact Nat.succ_lt_succ (natDegree_lt_natDegree hp h)

end Row

end ThreeBody.Space.RootSigns
