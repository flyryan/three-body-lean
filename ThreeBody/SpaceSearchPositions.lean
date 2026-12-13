module

public import ThreeBody.SpaceSearchRead

/-! # Certified rational positions with errors in the two mass fractions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

variable {f g : ℚ} {M : Masses} {u : ℝ}

structure FractionsAt (M : Masses) (k : ℕ) (f g : ℚ) : Prop where
  second : |M.m₂/M.total - f| ≤ (noise k:ℝ)
  third : |M.m₃/M.total - g| ≤ (noise k:ℝ)

lemma FractionsAt.exact {k : ℕ} (hf : M.m₂/M.total = f) (hg : M.m₃/M.total = g) :
    FractionsAt M k f g := by
  constructor <;> simp only [hf,hg,sub_self,abs_zero] <;> exact (noise_pos _).le

lemma fractions_error (m : FractionsAt M b.k f g) (o : Oracle)
    (hp : ‖rawPhase (lift (midVector o b))‖ ≤ 2 / (high o b:ℝ)) :
    ‖projected M (lift (midVector o b)) - realize (positions o b f g)‖ ≤
      8*(noise b.k:ℝ)/(high o b:ℝ)^2 := by
  let p := rawPhase (lift (midVector o b))
  let X := Q p.1.1
  let Y := -Q p.1.2.2
  let c := M.center (0,X,Y)
  let d := (f:ℝ) • X + (g:ℝ) • Y
  have hx : ‖X‖ ≤ (2/(high o b:ℝ))^2 := by
    rw [show X = Q p.1.1 from rfl,Q_norm]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_fst_le p.1).trans ((norm_fst_le p).trans hp)) _
  have hy : ‖Y‖ ≤ (2/(high o b:ℝ))^2 := by
    rw [show Y = -Q p.1.2.2 from rfl,norm_neg,Q_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le p.1.2).trans
      ((norm_snd_le p.1).trans ((norm_fst_le p).trans hp))) _
  rw [realize_positions]
  change ‖((0:E),X,Y) - (c,c,c) - (-d,X-d,Y-d)‖ ≤ _
  have he : ((0:E),X,Y) - (c,c,c) - (-d,X-d,Y-d) = (d-c,d-c,d-c) := by
    ext <;> simp
    ring
  simp only [he,Prod.norm_def,max_self,norm_sub_rev d]
  have he' : c - d = (M.m₂/M.total - f) • X + (M.m₃/M.total - g) • Y := by
    simp only [c,d,Masses.center,smul_zero,zero_add,div_eq_mul_inv]
    module
  rw [he']
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  have hk := (noise_pos b.k).le
  exact (add_le_add (mul_le_mul m.second hx (norm_nonneg _) hk)
    (mul_le_mul m.third hy (norm_nonneg _) hk)).trans_eq (by ring)

theorem rational_sound (ok : check o ε b = true) (H : AccurateAt o a T b)
    (D : DiskData v a) (m : FractionsAt M b.k f g) (hu : |u| < 1) (ht : stamp (v u) = T) :
    ‖projected M (v u) - realize (positions o b f g)‖ < (ε:ℝ) := by
  have hw : ‖lift (midVector o b)‖ ≤ 2 := by
    have hn := norm_le_norm_sub_add (lift (midVector o b)) (v u)
    rw [norm_sub_rev] at hn
    obtain ⟨_,_,_,_,hs,_⟩ := (check_real _ _ _).mp ok
    linarith only [hn,D.bounded _ hu,state_bound ok H D hu ht,hs]
  have hp : ‖rawPhase (lift (midVector o b))‖ ≤ 2 / (high o b:ℝ) := by
    have hh := high_pos ok H D
    rw [rawPhase,norm_smul,Real.norm_eq_abs,← cast_high,abs_of_pos (inv_pos.mpr hh),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_fst_le _).trans hw) hh.le
  exact ((norm_sub_le_norm_sub_add_norm_sub _ (projected M (lift (midVector o b))) _).trans
    (add_le_add le_rfl (fractions_error m o hp))).trans_lt (sound_with_margin ok H D M hu ht)

end Search

end ThreeBody.Space
