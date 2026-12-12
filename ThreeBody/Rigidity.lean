module

public import ThreeBody.Endpoints

/-!
# Endpoint rigidity on a common physical clock

Compare in both directions. Different endpoint scales would make the two
scalar inequalities inconsistent. Equality forces equality of every distance
and of the velocity tensors on the open prefix.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)

lemma scale_rigid {s j k : ℝ} (hs : 0 < s) (hj : 0 < j)
    (h1 : (3+s^2)*j ≤ 4*k) (h2 : (3+(s⁻¹)^2)*k ≤ 4*j) : s = 1 ∧ k = j := by
  have ha := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3*s^2+1)
  field_simp at h2
  have hb : 3*(s^2-1)^2*j ≤ 0 := by linarith only [ha,h2]
  have he : s^2-1 = 0 := by
    by_contra hn
    exact (not_lt_of_ge hb) (by positivity)
  have h : s = 1 := by nlinarith
  subst s
  exact ⟨rfl,by linarith⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι] {D : Euler ι}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Path E} {T : ℝ} {J K : ℝ → ℝ}

structure Locked (D : Euler ι) (P Q : Path E) (t : ℝ) : Prop where
  lengths : ∀ i, D.sep (Q.x t) (Q.y t) i = D.sep (P.x t) (P.y t) i
  first : Q.v t = (P.tensor t).X (Q.x t) (Q.y t)
  second : Q.w t = (P.tensor t).Y (Q.x t) (Q.y t)

namespace Motion
variable (H : Motion D T P) (G : Motion D T Q) (U : Unaligned P T) (Z : Unaligned Q T)
include H G U Z

lemma same_scale (V : Virial T P J) (W : Virial T Q K) {s : ℝ}
    (hs : 0 < s) (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T) :
    s = 1 ∧ K T = J T := by
  have hx' : P.x T = s⁻¹ • Q.x T := by rw [hx,inv_smul_smul₀ hs.ne']
  have hy' : P.y T = s⁻¹ • Q.y T := by rw [hy,inv_smul_smul₀ hs.ne']
  exact scale_rigid hs (H.J_pos V) (H.terminal V U G W hx hy) (G.terminal W Z H V hx' hy')

theorem common_clock {s : ℝ} (hs : 0 < s)
    (hx : Q.x T = s • P.x T) (hy : Q.y T = s • P.y T) :
    s = 1 ∧ ∀ t ∈ Ioo 0 T, Locked D P Q t := by
  obtain ⟨J,V⟩ := H.virial U
  obtain ⟨K,W⟩ := G.virial Z
  obtain ⟨he,hjk⟩ := H.same_scale G U Z V W hs hx hy
  have h0 (t : ℝ) (ht : t ∈ Ioo 0 T) : comparison P Q J K t = 0 := by
    have h := H.compare_upper V U G W hx hy ht
    rw [he,hjk] at h
    exact le_antisymm (by linarith) (H.compare_nonneg V U G W ht)
  refine ⟨he,fun t ht => ?_⟩
  have hd : HasDerivAt (comparison P Q J K) 0 t := by
    apply (hasDerivAt_const t 0).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact h0 u hu
  have hz := (H.compare_deriv V U G W ht).unique hd
  have hn := D.defect_nonneg (H.reg t ht) (G.reg t ht)
  unfold residual at hz
  obtain ⟨hdef,hsq⟩ := (add_eq_zero_iff_of_nonneg hn
    (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hz
  obtain ⟨h1,h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq
  exact ⟨D.lengths_eq (H.reg t ht) (G.reg t ht) hdef.le,
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))).symm,
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))).symm⟩

end Motion

end ThreeBody
