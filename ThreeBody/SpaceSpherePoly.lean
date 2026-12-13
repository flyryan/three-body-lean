module

public import ThreeBody.SpaceSphereScale

/-! # The homogeneous seventh-degree field equals the raw field times the perimeter -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma X₁_scale (M : Masses) (a : ℝ) (p : Phase) :
    X₁ M (a • p) = a^5 • X₁ M p := by
  rw [X₁,X₁,D₁_scale,r₂_smul,r₃_smul]
  change X _ (a^4 • D₁ M p) (a • p.1.1) (a • p.2.1) = _
  rw [X,X,Lt_smul,Lt_smul_right]
  module

lemma hY₁_scale (M : Masses) (e a : ℝ) (p : Phase) :
    hY₁ M e a (a • p) = a^5 • Y₁ M e p := by
  rw [hY₁,Y₁,D₁_scale,hA₁_scale]
  change Y _ (a^4 • D₁ M p) (a • p.1.1) (a • p.2.1) = _
  rw [Y,Y,Lt_smul,Lt_smul_right]
  module

lemma X₂_scale (M : Masses) (a : ℝ) (p : Phase) :
    X₂ M (a • p) = a^5 • X₂ M p := by
  rw [X₂,X₂,D₂_scale,r₃_smul,r₁_smul]
  change X _ (a^4 • D₂ M p) (a • p.1.2.1) (a • p.2.2.1) = _
  rw [X,X,Lt_smul,Lt_smul_right]
  module

lemma hY₂_scale (M : Masses) (e a : ℝ) (p : Phase) :
    hY₂ M e a (a • p) = a^5 • Y₂ M e p := by
  rw [hY₂,Y₂,D₂_scale,hA₂_scale]
  change Y _ (a^4 • D₂ M p) (a • p.1.2.1) (a • p.2.2.1) = _
  rw [Y,Y,Lt_smul,Lt_smul_right]
  module

lemma X₃_scale (M : Masses) (a : ℝ) (p : Phase) :
    X₃ M (a • p) = a^5 • X₃ M p := by
  rw [X₃,X₃,D₃_scale,r₁_smul,r₂_smul]
  change X _ (a^4 • D₃ M p) (a • p.1.2.2) (a • p.2.2.2) = _
  rw [X,X,Lt_smul,Lt_smul_right]
  module

lemma hY₃_scale (M : Masses) (e a : ℝ) (p : Phase) :
    hY₃ M e a (a • p) = a^5 • Y₃ M e p := by
  rw [hY₃,Y₃,D₃_scale,hA₃_scale]
  change Y _ (a^4 • D₃ M p) (a • p.1.2.2) (a • p.2.2.2) = _
  rw [Y,Y,Lt_smul,Lt_smul_right]
  module

lemma db_scale (a : ℝ) (u w x y : U) :
    db (a • u) (a • w) (a^5 • x) (a^5 • y) = a^6 • db u w x y := by
  rw [db,db,B_smul,B_smul]
  module

lemma numerator_scale (M : Masses) (e a : ℝ) (hp : 0 < R p) :
    numerator M e a (a • p) = a^6 • R p • delta M e p := by
  rw [numerator,X₁_scale,X₂_scale,X₃_scale,hY₁_scale,hY₂_scale,hY₃_scale,delta_eq M e hp]
  simp only [Prod.smul_fst,Prod.smul_snd,db_scale,smul_add]

theorem poly_scale (M : Masses) (e h : ℝ) (hp : 0 < R p) :
    poly M e h (h • p) = h^7 • R p • field M e p := by
  rw [poly,R_smul,X₁_scale,X₂_scale,X₃_scale,hY₁_scale,hY₂_scale,hY₃_scale,
    numerator_scale M e h hp,field]
  simp only [Prod.smul_fst,Prod.smul_snd,Lt_smul,Lt_smul_right,Prod.smul_mk,Prod.ext_iff]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> module

lemma n_pack (M : Masses) (e t : ℝ) (hp : 0 < R p) :
    n M e (pack p t) = height p t • (R p * height p t ^ 7) • field M e p := by
  rw [n,pack,poly_scale M e _ hp,mul_comm (R p),mul_smul]

lemma ell_pack (p : Phase) (t : ℝ) :
    ell (pack p t) = height p t * ((R p * height p t ^ 7) * vol p) := by
  rw [ell,pack,R_smul,vol_smul]
  ring

end ThreeBody.Space
