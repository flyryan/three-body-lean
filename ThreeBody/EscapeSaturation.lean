module

public import ThreeBody.EscapePatch

/-! # Countable control of all existing finite-time endpoints -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open MeasureTheory

variable {F : E → E} {O K : Set E} {T S R : ℝ} {z w : ℝ → E}
variable {κ : NNReal} {v : ℝ}

/-- D can be any set of allowed pairs (initial state, duration). -/
def ends (F : E → E) (O : Set E) (D : Set (E × ℝ)) : Set E :=
  {y | ∃ (T : ℝ) (z : ℝ → E), 0 ≤ T ∧ (z 0,T) ∈ D ∧
    FlowPiece F (· ∈ O) T z ∧ z T = y}

variable [FiniteDimensional ℝ E]

lemma compact_parts (hO : IsOpen O) :
    ∃ k : ℕ → Set E, (∀ n, IsCompact (k n) ∧ k n ⊆ O) ∧
      ∀ C ⊆ O, IsCompact C → ∃ n, C ⊆ k n := by
  let : LocallyCompactSpace O := hO.locallyCompactSpace
  let S := CompactExhaustion.choice O
  let g : O → E := Subtype.val
  refine ⟨fun n => g '' (S n),?_,?_⟩
  · intro n
    refine ⟨(S.isCompact n).image continuous_subtype_val,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  intro C hsub hC
  have he : C ⊆ range g := fun x hx => ⟨⟨x,hsub hx⟩,rfl⟩
  have hc : IsCompact (g ⁻¹' C) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hC he
  obtain ⟨n,hn⟩ := S.exists_superset_of_isCompact hc
  exact ⟨n,fun x hx => ⟨⟨x,hsub hx⟩,hn hx,rfl⟩⟩

/-- A maximal solution, an existence theorem and a globally defined flow
are all unnecessary. Each segment in the relation lies in one compact part. -/
theorem ends_dim (hO : IsOpen O) (hs : ∀ x ∈ O, ContDiffAt ℝ 1 F x)
    (D : Set (E × ℝ)) : dimH (ends F O D) ≤ dimH D := by
  obtain ⟨k,hk,cover⟩ := compact_parts hO
  have h : ends F O D ⊆ ⋃ n : ℕ, ⋃ m : ℕ, patch F (k n) m D := by
    rintro _ ⟨t,z,ht,hd,hz,rfl⟩
    obtain ⟨m,hm⟩ := exists_nat_ge t
    have hC := isCompact_Icc.image_of_continuousOn (piece_cont hz)
    have hsub : z '' Icc 0 t ⊆ O := by
      rintro _ ⟨u,hu,rfl⟩
      exact (hz u hu).1
    obtain ⟨n,hn⟩ := cover _ hsub hC
    refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨m,t,z,⟨ht,hm⟩,hd,?_,rfl⟩⟩
    intro u hu
    exact ⟨hn (mem_image_of_mem _ hu),(hz _ hu).2⟩
  apply (dimH_mono h).trans
  rw [dimH_iUnion]
  refine iSup_le fun n => ?_
  rw [dimH_iUnion]
  exact iSup_le fun m => patch_dim (hk n).1 (fun x hx => hs x ((hk n).2 hx)) m D

end ThreeBody.Release.Escape
