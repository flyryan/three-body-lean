module

public import ThreeBody.SpatialSignalFinite

/-! # The first finitely many tests determine every equality in a sequence -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {U V : Type} {s : Set (U → ℝ)} {S : Set (V → ℝ)}

lemma pullback {q : V → U} (g : ∀ y ∈ s, y ∘ q ∈ S) {v : U → ℝ}
    (h : v ∈ Algebra.adjoin ℝ s) : v ∘ q ∈ Algebra.adjoin ℝ S := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (g x hx)
  | algebraMap r => exact (Algebra.adjoin ℝ S).algebraMap_mem r
  | add x y _ _ hx hy => exact (Algebra.adjoin ℝ S).add_mem hx hy
  | mul x y _ _ hx hy => exact (Algebra.adjoin ℝ S).mul_mem hx hy

theorem compare_finitely (hs : s.Finite) (a : ℕ → U → ℝ)
    (ha : ∀ i, a i ∈ Algebra.adjoin ℝ s) :
    ∃ n : ℕ, ∀ x y : U, (∀ i ≤ n, a i x = a i y) → ∀ i, a i x = a i y := by
  let S : Set (U × U → ℝ) :=
    (fun v => v ∘ Prod.fst) '' s ∪ (fun v => v ∘ Prod.snd) '' s
  let b := fun (i : ℕ) (z : U × U) => a i z.1 - a i z.2
  have hb (i : ℕ) : b i ∈ Algebra.adjoin ℝ S := by
    exact (Algebra.adjoin ℝ S).sub_mem
      (pullback (q:=Prod.fst) (fun v hv => Or.inl ⟨v,hv,rfl⟩) (ha i))
      (pullback (q:=Prod.snd) (fun v hv => Or.inr ⟨v,hv,rfl⟩) (ha i))
  have hf : S.Finite := (hs.image _).union (hs.image _)
  obtain ⟨n,hn⟩ := finite_zero hf b hb
  exact ⟨n,fun x y h i => sub_eq_zero.mp
    (hn (x,y) (fun j hj => sub_eq_zero.mpr (h j hj)) i)⟩

end ThreeBody.Space.Signal
