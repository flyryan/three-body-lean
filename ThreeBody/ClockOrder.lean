module

public import ThreeBody.Fold

/-! # Scaling identities and strict order for nonnegative energy or dilation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


/-- Time is multiplied by the cube of u and length by its square. -/
def Euler.Path.longer (P : Path E) (u : ℝ) := P.stretch (u^2) (u^3)⁻¹

lemma clock_root (ht : 0 < T) (hs : 0 < S) :
    ∃ u : ℝ, 0 < u ∧ T = u^3*S := by
  have h := div_pos ht hs
  refine ⟨(T/S) ^ (1/3 : ℝ),by positivity,?_⟩
  rw [← Real.rpow_mul_natCast h.le]
  norm_num
  field_simp

lemma longer_root (ht : S < T) (hs : 0 < S) :
    ∃ u : ℝ, 1 < u ∧ T = u^3*S := by
  obtain ⟨u,hu,he⟩ := clock_root (hs.trans ht) hs
  refine ⟨u,?_,he⟩
  by_contra! h
  have hh := pow_le_pow_left₀ hu.le h 3
  rw [one_pow] at hh
  linarith only [he,ht,mul_le_mul_of_nonneg_right hh hs.le]

namespace Flight
variable {u : ℝ} (H : Flight D T P) (G : Flight D S Q)
include G

lemma longer (hu : 0 < u) (he : T = u^3*S) : Flight D T (Q.longer u) ∧
    (Q.longer u).x T = u^2 • Q.x S ∧ (Q.longer u).y T = u^2 • Q.y S ∧
    (Q.longer u).radial T = u * Q.radial S ∧
    (Q.longer u).h D T = Q.h D S / u^2 ∧
    (Q.longer u).valueAt D T = u * Q.valueAt D S := by
  have hb : (u^3)⁻¹*T = S := by rw [he]; field_simp
  have hp := sq_pos_of_pos hu
  have hf : (u^2)^3*((u^3)⁻¹)^2 = 1 := by field_simp
  have hg : (u^2)^2*(u^3)⁻¹ = u := by field_simp
  exact ⟨G.stretch hp (by positivity) hb hf,Q.stretch_x hb,Q.stretch_y hb,
    by rw [Path.longer,Q.stretch_radial hb,hg],Q.stretch_h hp hb hf,
    by rw [Path.longer,Q.stretch_cost hp hb hf,hg]⟩

include H

lemma universal_bound (hu : 0 < u) (he : T = u^3*(2*S)) :
    2*P.valueAt D T-P.radial T ≤ 4*u*Q.valueAt D S := by
  obtain ⟨F,_,_,_,_,hf⟩ := G.longer (T := u^3*S) hu rfl
  have h := H.folded F (by linarith only [he])
  rw [hf] at h
  linarith only [h]

variable [Nonempty ι]

lemma compare_scale (hu : 1 < u) (he : T = u^3*S)
    (hx : Q.x S = P.x T) (hy : Q.y S = P.y T) :
    u^4*P.radial T < u*Q.radial S ∧
    4*u*Q.radial S-(3+u^4)*P.radial T+6*T*(P.h D T - Q.h D S/u^2) > 0 ∧
    (3+(u^2)⁻¹^2)*(u*Q.radial S)-4*P.radial T+6*T*(P.h D T - Q.h D S/u^2) ≤ 0 := by
  have hp := one_pos.trans hu
  obtain ⟨F,ha,hb,hc,hd,_⟩ := G.longer hp he
  rw [hx] at ha
  rw [hy] at hb
  have hf : 1 < u^2 := by nlinarith only [hu]
  have ht := H.radial_growth F hf ha hb
  have hl := H.strict_support F (by positivity) hf.ne' ha hb
  have ha' : P.x T = (u^2)⁻¹ • (Q.longer u).x T := by
    rw [ha,inv_smul_smul₀ (by positivity)]
  have hb' : P.y T = (u^2)⁻¹ • (Q.longer u).y T := by
    rw [hb,inv_smul_smul₀ (by positivity)]
  have hm := F.support H ha' hb'
  unfold Path.valueAt at hl hm
  rw [hc,hd] at hl hm
  rw [hc] at ht
  exact ⟨by linarith only [ht],by linarith only [hl],by linarith only [hm]⟩

lemma ordered (hs : S < T) (hx : Q.x S = P.x T) (hy : Q.y S = P.y T)
    (hd : 0 ≤ P.radial T) :
    P.radial T < Q.radial S ∧ (0 ≤ P.h D T → P.h D T < Q.h D S) := by
  obtain ⟨u,hu,he⟩ := longer_root hs G.time
  obtain ⟨h1,_,h2⟩ := H.compare_scale G hu he hx hy
  have hp := one_pos.trans hu
  have h3 : 1 < u^3 := one_lt_pow₀ hu (by decide)
  have hq : u^3*P.radial T < Q.radial S := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h1]
  have hD : P.radial T < Q.radial S := (le_mul_of_one_le_left hd h3.le).trans_lt hq
  refine ⟨hD,fun h => ?_⟩
  have hr : 4*P.radial T < (3+(u^2)⁻¹^2)*(u*Q.radial S) := by
    field_simp
    have hg : u^4 > 1 := one_lt_pow₀ hu (by decide)
    linarith only [hq,mul_le_mul_of_nonneg_right hg.le (hd.trans hD.le)]
  have hE : P.h D T < Q.h D S / u^2 := by
    apply lt_of_mul_lt_mul_left _ H.time.le
    linarith only [hr,h2]
  exact (le_mul_of_one_le_right h (one_lt_pow₀ hu (by decide : 2 ≠ 0)).le).trans_lt
    ((lt_div_iff₀ (by positivity)).mp hE)

end Flight

end ThreeBody
