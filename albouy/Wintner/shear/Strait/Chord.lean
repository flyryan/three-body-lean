module

public import Strait.Step

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]

def dirs (X Y : ι→ℝ) :=
  (univ : Finset ι).offDiag.image (fun p => rel X Y p.1 p.2)

lemma dir_mem (X Y : ι→ℝ) {i j : ι} (e : i≠j) :
    rel X Y i j∈dirs X Y :=
  mem_image.mpr ⟨(i,j),by simp [e],rfl⟩

lemma dir_card (X Y : ι→ℝ) :
    (dirs X Y).card ≤ (Fintype.card ι).choose 2 := by
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let d : Finset (ι×ι) := (Finset.univ ×ˢ Finset.univ).filter fun p => p.1<p.2
  have h : dirs X Y ⊆ d.image (fun p=>rel X Y p.1 p.2) := by
    intro k hk
    obtain ⟨⟨i,j⟩,hj,rfl⟩ := mem_image.mp hk
    have e : i≠j := (mem_offDiag.mp hj).2.2
    rcases lt_or_gt_of_ne e with b|b
    · exact mem_image.mpr ⟨(i,j),by simp [d,b],rfl⟩
    refine mem_image.mpr ⟨(j,i),by simp [d,b],?_⟩
    change (Y i-Y j)/(X i-X j)=(Y j-Y i)/(X j-X i)
    rw [← neg_div_neg_eq,neg_sub,neg_sub]
  apply ((Finset.card_le_card h).trans card_image_le).trans
  unfold d
  rw [card_product_filter_lt,card_univ]

def sieve (S : Finset ℝ) (s : ℝ) : Polynomial ℝ :=
  ∏ t∈S.erase s,C (s-t)⁻¹ * (Polynomial.X-C t)

lemma sieve_at {S : Finset ℝ} (s : ℝ) {t : ℝ} (b : t∈S) :
    (sieve S s).eval t=if t=s then 1 else 0 := by
  simp only [sieve,eval_prod,eval_mul,eval_sub,eval_C,eval_X]
  split
  · next e =>
    subst t
    apply Finset.prod_eq_one
    intro k hk
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (mem_erase.mp hk).1.symm)
  · next e =>
    exact Finset.prod_eq_zero (mem_erase.mpr ⟨e,b⟩) (by simp)

lemma sieve_bound {S : Finset ℝ} {s : ℝ} (h : s∈S) :
    (sieve S s).natDegree<S.card := by
  apply lt_of_le_of_lt (natDegree_prod_le _ _)
  have e : ∀ t : ℝ, (C (s-t)⁻¹ * (Polynomial.X-C t)).natDegree≤1 :=
    fun t => (natDegree_C_mul_le _ _).trans (natDegree_sub_le _ _ |>.trans (by simp))
  refine lt_of_le_of_lt (sum_le_sum (fun t _ => e t)) ?_
  simpa using card_erase_lt_of_mem h

end Strait
