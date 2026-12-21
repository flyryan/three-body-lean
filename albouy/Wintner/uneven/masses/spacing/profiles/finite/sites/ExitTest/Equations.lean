module

public import ExitTest.Rank

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}


/-- Only equalities and sign tests on the entries. The positive signs on R are
essential for the physical force law. -/
structure Input (m : ι→ℝ) (u b : Row ι ℝ) (z : Name ι → ℝ) : Prop where
  clock : z time=0
  weight : ∀ i, z (mass i)=m i
  velocity : ∀ i k, z (U i k)=u i k
  offset : ∀ i k, z (Y i k)=b i k
  zero : ∀ i k, z (W i k)=0
  diagonal : ∀ i, z (R i i)=0
  gap : ∀ i j, i≠j → 0<z (R i j) ∧
    z (R i j)^2*((u j-u i) ⬝ᵥ (u j-u i))=1

omit [Fintype ι] in
lemma Input.away {z : Name ι → ℝ} (h : Input m u b z) : Four.Apart u := by
  intro i j e f
  have x:=(h.gap i j e).2
  rw [f,sub_self,dotProduct_zero,mul_zero] at x
  exact zero_ne_one x

omit [Fintype ι] in
lemma input_iff (z : Name ι → ℝ) :
    Input m u b z ↔ Four.Apart u ∧ z=data m u b := by
  constructor
  · intro h
    refine ⟨h.away,?_⟩
    funext w
    cases w with
    | time => exact h.clock
    | mass i => exact h.weight i
    | U i k => exact h.velocity i k
    | Y i k => exact h.offset i k
    | W i k => exact h.zero i k
    | R i j =>
      by_cases e : i=j
      · subst j
        simp [data,h.diagonal,len,root_real]
      obtain ⟨p,q⟩:=h.gap i j e
      have a:=len_pos (sub_ne_zero.mpr (h.away j i (Ne.symm e)))
      rw [←len_sq,←mul_pow] at q
      have k := (sq_eq_sq₀ (mul_pos p a).le (show (0:ℝ) ≤ 1 by norm_num)).mp
        (q.trans (one_pow 2).symm)
      change z (R i j)=_⁻¹
      exact eq_inv_of_mul_eq_one_left k
  rintro ⟨d,rfl⟩
  refine ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro i
    simp [data,len,root_real]
  intro i j e
  have a:=len_pos (sub_ne_zero.mpr (d j i e.symm))
  exact ⟨inv_pos.mpr a,by
    rw [data,←len_sq,←mul_pow,inv_mul_cancel₀ a.ne',one_pow]⟩

def Feasible (L : List (Algebraic ι)) (m : ι → ℝ) (u b : Row ι ℝ) :=
  ∃ z, Input m u b z ∧ zeros L z ∧ MvPolynomial.aeval z (rankTest ι) ≠ 0

lemma feasible_data (L : List (Algebraic ι)) :
    Feasible (L.flatMap coefficients) m u b ↔
      Four.Apart u ∧ Passes L m u b ∧ ¬ Common u b := by
  simp only [Feasible,input_iff]
  constructor
  · rintro ⟨z,⟨a,rfl⟩,z0,zh⟩
    exact ⟨a,(coefficients_iff L).mpr z0,mt (rank_iff m u b).mpr zh⟩
  rintro ⟨a,h,p⟩
  exact ⟨_,⟨a,rfl⟩,(coefficients_iff L).mp h,mt (rank_iff m u b).mp p⟩

theorem algebraic (o : ι) : ∃ L : List (Algebraic ι),
    ∀ (m : ι→ℝ) (u b : Row ι ℝ), (∀ i,0<m i) →
      (Realized m u b ↔ Feasible L m u b) := by
  obtain ⟨L,_,f⟩:=finite o
  refine ⟨L.flatMap coefficients,?_⟩
  intro m u b p
  rw [feasible_data]
  constructor
  · intro r
    have d : Four.Apart u := by
      obtain ⟨T,q,v,s,_⟩:=r
      exact s.away
    exact ⟨d,(f m u b p d).mp r⟩
  rintro ⟨d,h⟩
  exact (f m u b p d).mpr h

end ExitTest
