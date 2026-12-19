module

public import Axis.Triangle

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}

variable {m b z : Label→F} {i j k l : Label}


variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ}

theorem five_of_six {T : Finset Edge} (sub : T⊆pairs) (q : 4<T.card) :
    ∃ i j k l, All i j k l ∧ ∀ r s, r≠s → (r=i ∨ r=j) → ((r,s)∈T ∨ (s,r)∈T) := by
  have n : (pairs \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset sub,six]; omega
  obtain ⟨k,l,h,p⟩ : ∃ k l, k≠l ∧ ∀ x∈pairs \ T, x=(k,l) := by
    by_cases e : pairs \ T = ∅
    · exact ⟨0,1,by decide,by simp [e]⟩
    have d := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    obtain ⟨⟨k,l⟩,g⟩ := card_eq_one.mp (show (pairs \ T).card=1 by omega)
    have m := mem_sdiff.mp (show (k,l)∈pairs \ T by simp [g])
    exact ⟨k,l,(show k<l from (mem_filter.mp m.1).2).ne,by simp [g]⟩
  obtain ⟨i,j,d⟩ := All.extend h
  refine ⟨i,j,k,l,d.roll.roll,?_⟩
  intro r s rs w
  have a : r≠k := w.elim (fun q => q.symm ▸ d.ik.symm) (fun q => q.symm ▸ d.il.symm)
  have b : r≠l := w.elim (fun q => q.symm ▸ d.jk.symm) (fun q => q.symm ▸ d.jl.symm)
  by_contra! bad
  rcases lt_or_gt_of_ne rs with m|m
  · exact a (congrArg Prod.fst (p (r,s) (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,m⟩,bad.1⟩)))
  exact b (congrArg Prod.snd (p (s,r) (mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,m⟩,bad.2⟩)))

namespace Full
variable (u : Full D m b z) (w : ∀ r∈still D, r≠0 → v r=1)
include u w

theorem dark5 (d : All i j k l) (a : Dark v b z i j)
    (c : Dark v b z i k) (e : Dark v b z i l)
    (f : Dark v b z j k) (g : Dark v b z j l) : False := by
  let r n := z n - z i - (b n-b i)*proj b z i j
  have T (n) (x : Dark v b z i n) (p : v (proj b z i j-proj b z i n)<1) : v (r n)<1 := by
    have t : r n=(b i-b n)*(proj b z i j-proj b z i n) := by
      rw [mul_sub,proj,proj,mul_div_cancel₀ _ (sub_ne_zero.mpr x.1)]
      unfold r proj;ring
    rw [t];exact mulLittle (u.side w x.1).le p
  have V : v (∑ n,m n*b n*r n)<1 := by
    apply v.map_sum_lt one_ne_zero
    intro n _
    have bnd (x : F) (hx : x∈still D) : v x ≤1 := by
      by_cases s : x=0
      · rw [s];exact bzero
      exact (w x hx s).le
    apply mulLittle (bnd _ ((still D).mul_mem (u.mass n) (u.fixed n)))
    rcases d.cases n with rfl|rfl|rfl|rfl
    · simp [r]
    · exact T _ a (by simp)
    · exact T _ c (u.transfer w a c f)
    exact T _ e (u.transfer w a e g)
  have eq (n : Label) : m n*b n*r n=m n*b n*z n-
      m n*b n*(z i-b i*proj b z i j)-m n*b n^2*proj b z i j := by unfold r;ring
  simp only [eq,sum_sub_distrib,←sum_mul,u.center,u.orth,zero_mul,sub_zero,zero_sub] at V
  change v (-(normB m b * proj b z i j)) < 1 at V
  rw [v.map_neg,map_mul,w _ u.norm_fixed u.axes,a.unit,one_mul] at V
  exact lt_irrefl _ V
end Full
end Axis
namespace Axis
open Four Finset
variable {F : Type} [Field F] [LinearOrder F]
    {D : Derivation ℤ F F} {m b z : Label → F}

theorem Full.few (u : Full D m b z) {d : Edge→F}
    (e : ∀ i∈activeSet b, d i^2=1+(X b z i)^2) : Few D (activeSet b) d := by
  intro Γ _ v w
  by_contra! n
  let T := (activeSet b).filter fun i => v (d i)<1
  obtain ⟨i,j,k,l,r,h⟩ := five_of_six
    (show T⊆pairs from (filter_subset _ _).trans (filter_subset _ _)) n
  have V (x : Edge) (t : x∈T) : Dark v b z x.1 x.2 := by
    obtain ⟨a,c⟩ := mem_filter.mp t
    refine ⟨(belongs.mp a).2,?_⟩
    change v (1+(X b z x)^2)<1
    rw [←e x a,map_pow]
    exact pow_small c (by decide)
  have H (p q : Label) (a : p≠q) (c : p=i ∨ p=j) : Dark v b z p q :=
    (h p q a c).elim (V _) (fun o => (V _ o).reverse)
  exact u.dark5 w r (H _ _ r.ij (.inl rfl)) (H _ _ r.ik (.inl rfl))
    (H _ _ r.il (.inl rfl)) (H _ _ r.jk (.inr rfl)) (H _ _ r.jl (.inr rfl))
end Axis
