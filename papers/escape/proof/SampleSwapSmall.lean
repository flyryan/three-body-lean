import SampleSwapExchange

/-! The lowest nonzero power gives an equation at the small-parameter limit. -/
namespace Three.SampleSwap
noncomputable section
open Polynomial Filter Topology
variable {R : Type} [CommRing R]


variable {α : Type} {l : Filter α} {y t : α → ℝ} {a b : ℝ}

lemma along (φ : R →+* ℝ) (p : Polynomial R) (h : Tendsto y l (𝓝 a)) :
    Tendsto (fun i => read φ (y i) p) l (𝓝 (read φ a p)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ u v => simp only [map_add]; exact u.add v
  | monomial n r =>
    simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,read_C,read_X]
    exact (h.pow _).const_mul _

lemma both (φ : R →+* ℝ) (p : Polynomial (Polynomial R)) (h : Tendsto y l (𝓝 a))
    (r : Tendsto t l (𝓝 b)) :
    Tendsto (fun i => read (read φ (y i)) (t i) p) l (𝓝 (read (read φ a) b p)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ u v => simp only [map_add]; exact u.add v
  | monomial n z =>
    simp only [←C_mul_X_pow_eq_monomial,map_mul,map_pow,read_C,read_X]
    exact (along φ z h).mul (r.pow _)

theorem small {p : Polynomial (Polynomial R)} (hp : p ≠ 0) :
    ∃ q : Polynomial R, q ≠ 0 ∧
    ∀ (φ : R →+* ℝ) {α : Type} {l : Filter α} [l.NeBot] {y t : α → ℝ} {a : ℝ},
      Tendsto y l (𝓝 a) → Tendsto t l (𝓝[>] 0) →
      (∀ᶠ i in l, read (read φ (t i)) (y i) p = 0) → read φ a q = 0 := by
  obtain ⟨f,e,w⟩ := (exchange p).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (exchange_ne hp) 0
  rw [map_zero,sub_zero] at e w
  refine ⟨f.coeff 0, fun g => w (X_dvd_iff.mpr g),?_⟩
  intro φ α l hl y t a hy ht h
  have u := both φ f hy (ht.mono_right nhdsWithin_le_nhds)
  have v : ∀ᶠ i in l, read (read φ (y i)) (t i) f = 0 := by
    filter_upwards [h,ht.eventually self_mem_nhdsWithin] with i hi hpos
    rw [←reverse_read,e,map_mul,map_pow,read_X] at hi
    exact (mul_eq_zero.mp hi).resolve_left
      (pow_ne_zero _ (ne_of_gt (show 0 < t i from hpos)))
  have z : read (read φ a) 0 f = 0 :=
    tendsto_nhds_unique u ((tendsto_const_nhds (x:=(0:ℝ))).congr'
      (v.mono fun _ e => Eq.symm e))
  change f.eval₂ (read φ a) 0 = 0 at z
  rw [eval₂_eq_eval_map,←coeff_zero_eq_eval_zero,coeff_map] at z
  exact z

end
end Three.SampleSwap
