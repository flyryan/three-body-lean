module

public import ThreeBody.SpatialTransferModel

/-! # Integer transfers at any sufficiently large total -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

variable {P : Masses}

/-- Body 1 has fixed mass qn. The lighter bodies have integer masses j and n−j. -/
structure Integers (G q : ℝ) (n j : ℕ) (M : Masses) : Prop where
  gravity : M.G=G
  first : M.m₁=q*(n:ℝ)
  second : M.m₂=(j:ℝ)
  third : M.m₃=((n-j:ℕ):ℝ)
  smaller : j≤n-j

lemma integer (hn : 0<n) (hj : j≤n-j) (hl : j≤n) (h : Weights G q n (part n j) M) :
    Integers G q n j M := by
  have hp : (n:ℝ)≠0 := by positivity
  refine ⟨h.gravity,h.first,h.second.trans ?_,h.third.trans ?_,hj⟩
  · exact div_mul_cancel₀ _ hp
  rw [sub_mul,one_mul,part,div_mul_cancel₀ _ hp,Nat.cast_sub hl]

lemma Integers.unique (h : Integers G q n j M) (g : Integers G q n j P) : M=P := by
  have a := h.first.trans g.first.symm
  have b := h.second.trans g.second.symm
  have c := h.third.trans g.third.symm
  have d := h.gravity.trans g.gravity.symm
  cases M
  cases P
  congr

/-- Moving just one unit toward balance changes the least sufficient index. -/
theorem transfer (h : Best k) (hq : onset k<q) (hg : 0<G) :
    ∀ᶠ n in atTop, 0<n ∧ ∃ j M P, 0<j ∧ 2*(j+1)<n ∧
      Room (part n j) ∧ Room (part n (j+1)) ∧
      Integers G q n j M ∧ Integers G q n (j+1) P ∧ price M 18 ∧ price P 16 := by
  have hq' : 1≤q := by linarith only [h.bounds.1,hq]
  filter_upwards [adjacent h hq] with n hn
  obtain ⟨hp,j,hj,hj',hs,ht,hu,hv⟩ := hn
  have hw : (0:ℝ)<n := by exact_mod_cast hp
  obtain ⟨M,hm,_,_,_,h₁⟩ := model hg hq' hw hs
  obtain ⟨P,hp',_,_,h₂,_⟩ := model hg hq' hw ht
  exact ⟨hp,j,M,P,hj,hj',hs,ht,integer hp (by omega) (by omega) hm,
    integer hp (by omega) (by omega) hp',h₁.mpr hu,h₂.mpr hv⟩

theorem fifteen (hg : 0<G) :
    ∀ᶠ n in atTop, ∃ j M P, Integers G 15 n j M ∧ Integers G 15 n (j+1) P ∧
      price M 18 ∧ price P 16 := by
  obtain ⟨k,h⟩ := best
  filter_upwards [transfer h (show onset k<15 by linarith only [h.bounds.2]) hg] with n hn
  obtain ⟨_,j,M,P,_,_,_,_,x⟩ := hn
  exact ⟨j,M,P,x⟩

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
