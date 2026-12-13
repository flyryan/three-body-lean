module

public import ThreeBody.SpatialGlobalClosest

/-! # Separating the counts for each pair and proving an absent pair always stays clear -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {s e : ℝ} {ms : List Report} {τ : Fin ms.length → ℝ}

def ForPair (F : ℝ → Triple3) (s e : ℝ) (p : Pair) :=
  {t | t ∈ Ioo s e ∧ Visit F p t}

def indices (ms : List Report) (p : Pair) : Finset (Fin ms.length) :=
  Finset.univ.filter fun i => (ms.get i).label = p

theorem by_pair (he : Enumeration F s e ms τ) (p : Pair) :
    ForPair F s e p = τ '' (indices ms p : Set (Fin ms.length)) := by
  ext t
  rw [ForPair,mem_ofPred_eq,he.exact_iff]
  simp only [mem_image,Finset.mem_coe,indices,Finset.mem_filter,Finset.mem_univ,true_and]

theorem pair_count (he : Enumeration F s e ms τ) (p : Pair) :
    (ForPair F s e p).ncard = (indices ms p).card := by
  rw [by_pair he,Set.ncard_image_of_injective _ he.strict.injective,Set.ncard_coe_finset]

/-- A pair absent from the visit list never enters the band, even
transiently between the local minima of the other two pairs. -/
theorem excluded (he : Episodes F s e ms τ) (hl : Safe F s) (hr : Safe F e)
    {p : Pair} (hn : (indices ms p).card = 0) :
    ∀ x ∈ Icc s e, 3/5 ≤ distance F p x := by
  intro x hx
  by_contra! hd
  have hm : x ∈ CloseTimes F s e :=
    ⟨⟨lt_of_le_of_ne hx.1 (by intro h; exact hd.not_ge (by rw [← h]; exact hl p)),
      lt_of_le_of_ne hx.2 (by intro h; exact hd.not_ge (by rw [h]; exact hr p))⟩,p,hd⟩
  obtain ⟨i,hi⟩ := he.all x hm
  have hc := mem_connectedComponentIn hm
  rw [hi] at hc
  have hh : i ∈ indices ms p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,((he.pair i x hc p).mp hd).symm⟩
  rw [Finset.card_eq_zero.mp hn] at hh
  exact Finset.notMem_empty i hh

end Newton.Extended

end ThreeBody.Space
