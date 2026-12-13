module

public import ThreeBody.SpaceSpherePoly

/-! # Transforming both the lifted state and physical time to the sphere -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma sizeSq_deriv {z : ℝ → Phase} {u : ℝ} {v : Phase}
    (hz : HasDerivAt z v u) : HasDerivAt (fun s => sizeSq (z s)) (2 * dot (z u) v) u := by
  have a : HasDerivAt (fun s => (z s).2.1) v.2.1 u := hz.snd.fst
  have b : HasDerivAt (fun s => (z s).2.2.1) v.2.2.1 u := hz.snd.snd.fst
  have c : HasDerivAt (fun s => (z s).2.2.2) v.2.2.2 u := hz.snd.snd.snd
  convert! (((R_deriv hz).add a.norm_sq).add b.norm_sq).add c.norm_sq using 1
  unfold dot rateR
  ring

lemma height_deriv {z : ℝ → Phase} {t : ℝ → ℝ} {u b : ℝ} {v : Phase}
    (hz : HasDerivAt z v u) (ht : HasDerivAt t b u) :
    HasDerivAt (fun s => height (z s) (t s))
      (-(height (z u) (t u)^2 * (dot (z u) v + t u * b)) * height (z u) (t u)) u := by
  have hd : 0 < 1 + sizeSq (z u) + t u^2 :=
    lt_of_lt_of_le zero_lt_one (height_denom _ _)
  have hf : HasDerivAt (fun s => 1 + sizeSq (z s) + t s^2)
      (2 * dot (z u) v + 2*t u*b) u := by
    convert! ((sizeSq_deriv hz).const_add 1).add (ht.pow 2) using 1
    norm_num
  convert! (hf.sqrt hd.ne').inv (Real.sqrt_pos.mpr hd).ne' using 1
  unfold height
  have he := Real.sqrt_pos.mpr hd
  field_simp

lemma pack_rate {z : ℝ → Phase} {t : ℝ → ℝ} {u b : ℝ} {v : Phase}
    (hz : HasDerivAt z v u) (ht : HasDerivAt t b u)
    {N : Phase} {L C : ℝ} (hn : N = height (z u) (t u) • v) (hl : L = height (z u) (t u) * b)
    (hc : C = dot (pack (z u) (t u)).1 N + (pack (z u) (t u)).2.1 * L) :
    HasDerivAt (fun s => pack (z s) (t s))
      (N - C • (pack (z u) (t u)).1, L - C * (pack (z u) (t u)).2.1, -C * (pack (z u) (t u)).2.2) u := by
  have he : C = height (z u) (t u)^2 * (dot (z u) v + t u * b) := by
    rw [hc,hn,hl,pack,dot_smul]
    ring
  have hh := height_deriv hz ht
  rw [← he] at hh
  convert! (hh.smul hz).prodMk ((hh.mul ht).prodMk hh) using 1
  simp only [pack,hn,hl]
  exact Prod.ext (by module) (Prod.ext (by ring) rfl)

theorem pack_deriv {M : Masses} {e : ℝ} {z : ℝ → Phase} {t : ℝ → ℝ} {u : ℝ}
    (hp : 0 < R (z u))
    (hz : HasDerivAt z ((R (z u) * height (z u) (t u)^7) • field M e (z u)) u)
    (ht : HasDerivAt t ((R (z u) * height (z u) (t u)^7) * vol (z u)) u) :
    HasDerivAt (fun v => pack (z v) (t v)) (sphereField M e (pack (z u) (t u))) u :=
  pack_rate hz ht (n_pack M e (t u) hp) (ell_pack _ _) rfl

end ThreeBody.Space
