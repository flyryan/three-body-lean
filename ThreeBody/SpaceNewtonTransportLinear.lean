module

public import ThreeBody.SpaceNewtonTransportParameter

/-! # The linear acceleration variation for displacements and parameter shifts. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}

lemma variation_add (u v w : E) :
    variation u (v+w) = variation u v + variation u w := by
  rw [variation,variation,variation,inner_add_right]
  module

lemma variation_smul (u v : E) (r : ℝ) :
    variation u (r • v) = r • variation u v := by
  rw [variation,variation,real_inner_smul_right]
  module

def change (p q : Triple3) : Triple3 :=
  (variation (gaps p).1 (gaps q).1,variation (gaps p).2.1 (gaps q).2.1,
    variation (gaps p).2.2 (gaps q).2.2)

lemma change_add (P V Q : Triple3) : change P (V+Q) = change P V + change P Q := by
  simp only [change,gaps,Prod.fst_add,Prod.snd_add,add_sub_add_comm,variation_add]
  rfl

lemma change_smul (P V : Triple3) (c : ℝ) : change P (c • V) = c • change P V := by
  simp only [change,gaps,Prod.smul_fst,Prod.smul_snd,←smul_sub,variation_smul]
  rfl

lemma gravity_add (M : Masses) (P Q : Triple3) :
    gravity M (P+Q) = gravity M P + gravity M Q := by
  rw [←sub_eq_iff_eq_add,gravity_sub,add_sub_cancel_right]

lemma load_left_add (u v : E) (P : Triple3) : load (u+v) P = load u P + load v P := by
  simp only [load,PiLp.add_apply,Prod.mk_add_mk]
  congr 1
  · module
  congr 1 <;> module

lemma load_left_smul (c : ℝ) (u : E) (P : Triple3) : load (c • u) P = c • load u P := by
  simp only [load,PiLp.smul_apply,smul_eq_mul,Prod.smul_mk]
  congr 1
  · module
  congr 1 <;> module

def tangent (M : Masses) (P : Triple3) : (Triple3 × E) →ₗ[ℝ] Triple3 where
  toFun := fun e => gravity M (change P e.1) + load e.2 (pulls P)
  map_add' := by
    intro a b
    simp only [Prod.fst_add,Prod.snd_add,change_add,gravity_add,load_left_add]
    abel
  map_smul' := by
    intro r a
    simp only [Prod.smul_fst,Prod.smul_snd,change_smul,gravity_smul,load_left_smul,
      RingHom.id_apply,smul_add]

lemma tangent_sum (M : Masses) (P : Triple3) (ξ : Axis → ℝ) (V : Axis → Triple3)
    (u : Axis → E) :
    tangent M P (∑ i, ξ i • V i, ∑ i, ξ i • u i) =
    ∑ i, ξ i • tangent M P (V i,u i) := by
  have he : (∑ i, ξ i • (V i,u i)) = (∑ i, ξ i • V i, ∑ i, ξ i • u i) := by
    ext1 <;> simp [Prod.fst_sum,Prod.snd_sum]
  rw [←he,map_sum]
  simp only [map_smul]

end Transport

end Newton

end ThreeBody.Space
