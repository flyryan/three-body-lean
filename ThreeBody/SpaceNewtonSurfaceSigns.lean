module

public import ThreeBody.SpaceNewtonSurfaceTurn

/-! # Determine both crossing directions and all distances on either side. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

variable (hc : Clean F s e p t)
  (hi₀ : u₁ ∈ Ioo s t) (ho : u₂ ∈ Ioo t e)
  (h₁ : distance F p u₁ = 3/5) (h₂ : distance F p u₂ = 3/5)

include hc hi₀ h₁ in
lemma Clean.enter : ∃ v < 0, HasDerivAt (distance F p) v u₁ := by
  obtain ⟨v,hv,hn⟩ := hc.regular p u₁ ⟨hi₀.1.le,(hi₀.2.trans hc.here.2).le⟩ h₁
  refine ⟨v,lt_of_le_of_ne ?_ hn,hv⟩
  apply le_of_tendsto (hv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [Ioo_mem_nhdsGT hi₀.2] with x hx
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hc.inward hi₀.1.le hx.1 hx.2.le h₁.le).le)
    (sub_nonneg.mpr hx.1.le)

include hc ho h₂ in
lemma Clean.exit : ∃ v > 0, HasDerivAt (distance F p) v u₂ := by
  obtain ⟨v,hv,hn⟩ := hc.regular p u₂ ⟨(hc.here.1.trans ho.1).le,ho.2.le⟩ h₂
  refine ⟨v,lt_of_le_of_ne ?_ hn.symm,hv⟩
  apply ge_of_tendsto (hv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [Ioo_mem_nhdsGT ho.2] with x hx
  rw [slope_def_field]
  refine div_nonneg (sub_nonneg.mpr ?_) (sub_nonneg.mpr hx.1.le)
  by_contra! h
  exact (hc.outward ho.1.le hx.1 hx.2.le (h.le.trans h₂.le)).not_ge h.le

include hc hi₀ ho h₁ h₂

lemma Clean.between (hx : x ∈ Ioo u₁ u₂) : distance F p x < 3/5 := by
  rcases le_total x t with h|h
  · exact (hc.inward hi₀.1.le hx.1 h h₁.le).trans_eq h₁
  exact (hc.outward h hx.2 ho.2.le h₂.le).trans_eq h₂

lemma Clean.inside (hx : x ∈ Icc s e) (hd : distance F p x ≤ 3/5) :
    x ∈ Icc u₁ u₂ := by
  constructor
  · by_contra! h
    exact ((hc.inward hx.1 h hi₀.2.le hd).trans_le hd).ne h₁
  by_contra! h
  exact ((hc.outward ho.1.le h hx.2 hd).trans_le hd).ne h₂

theorem Clean.strict_iff (hx : x ∈ Icc s e) :
    distance F q x < 3/5 ↔ q = p ∧ x ∈ Ioo u₁ u₂ := by
  constructor
  · intro hd
    have he := hc.identify hx hd.le
    subst q
    have hw := hc.inside hi₀ ho h₁ h₂ hx hd.le
    exact ⟨rfl,lt_of_le_of_ne hw.1 (fun h => hd.ne (h ▸ h₁)),
      lt_of_le_of_ne hw.2 (fun h => hd.ne (h.symm ▸ h₂))⟩
  rintro ⟨rfl,ht⟩
  exact hc.between hi₀ ho h₁ h₂ ht

theorem Clean.equality_iff (hx : x ∈ Icc s e) :
    distance F q x = 3/5 ↔ q = p ∧ (x = u₁ ∨ x = u₂) := by
  constructor
  · intro hd
    have he := hc.identify hx hd.le
    subst q
    have hw := hc.inside hi₀ ho h₁ h₂ hx hd.le
    rcases lt_or_eq_of_le hw.1 with hl|hl
    · rcases lt_or_eq_of_le hw.2 with hr|hr
      · exact ((hc.between hi₀ ho h₁ h₂ ⟨hl,hr⟩).ne hd).elim
      exact ⟨rfl,Or.inr hr⟩
    exact ⟨rfl,Or.inl hl.symm⟩
  rintro ⟨rfl,h|h⟩
  · rwa [h]
  rwa [h]

end Surface

end Newton

end ThreeBody.Space
