module

public import ThreeBody.PowerTrack

/-! # An elementary primitive and its limit at infinite speed -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

/-- The rational terms come from the usual reduction of (1 + w²)⁻⁴. -/
def piece (n : ℕ) (w : ℝ) := w / (1 + w^2)^n

def primitive (w : ℝ) :=
  piece 3 w / 6 + 5 * piece 2 w / 24 + 5 * piece 1 w / 16 + 5 * arctan w / 16

lemma primitive_zero : primitive 0 = 0 := by simp [primitive,piece]

lemma primitive_deriv (w : ℝ) : HasDerivAt primitive (1 / (1+w^2)^4) w := by
  have hw : 0 < 1 + w^2 := by positivity
  have hi := hasDerivAt_id' w
  have hh := (hi.pow 2).const_add 1
  have hp (n : ℕ) := hi.div (hh.pow n) (show (1+w^2)^n ≠ 0 from (pow_pos hw n).ne')
  have hd := ((((hp 3).div_const 6).add (((hp 2).const_mul 5).div_const 24)).add
    (((hp 1).const_mul 5).div_const 16)).add (((hasDerivAt_arctan w).const_mul 5).div_const 16)
  convert! hd using 1
  norm_num
  field_simp
  ring

lemma piece_limit (n : ℕ) (hn : 1 ≤ n) : Tendsto (piece n) atTop (𝓝 0) := by
  have ht : Tendsto (fun w : ℝ => 1 / w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_const_nhds.squeeze' ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
    unfold piece
    positivity
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  rw [piece,div_le_div_iff₀ (by positivity) hw,one_mul,← sq]
  exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
    (le_self_pow₀ (by nlinarith [sq_nonneg w]) (by omega : n ≠ 0))

lemma primitive_limit : Tendsto primitive atTop (𝓝 (5 * π / 32)) := by
  have ha := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have h := ((((piece_limit 3 (by decide)).div_const 6).add
    (((piece_limit 2 (by decide)).const_mul 5).div_const 24)).add
    (((piece_limit 1 (by decide)).const_mul 5).div_const 16)).add
      ((ha.const_mul 5).div_const 16)
  convert! h using 2
  ring

/-- Multiplying by √(2k) cancels the chain-rule factor. -/
def moment (k v : ℝ) := √(2*k) * primitive (v / √(2*k))

lemma moment_zero (k : ℝ) : moment k 0 = 0 := by simp [moment,primitive_zero]

lemma moment_deriv {k : ℝ} (hk : 0 < k) (v : ℝ) :
    HasDerivAt (moment k) (1 / (1 + v^2 / (2*k))^4) v := by
  have hs : 0 < √(2*k) := by positivity
  have hd := ((primitive_deriv (v / √(2*k))).comp v
    ((hasDerivAt_id' v).div_const (√(2*k)))).const_mul (√(2*k))
  convert! hd using 1
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*k)]
  field_simp

lemma moment_limit {ι : Type*} {L : Filter ι} {k v : ι → ℝ} {s : ℝ}
    (hs : 0 < s) (hk : Tendsto k L (𝓝 s)) (hv : Tendsto v L atTop) :
    Tendsto (fun i => moment (k i) (v i)) L (𝓝 (√(2*s) * (5*π/32))) := by
  have hc := (hk.const_mul 2).sqrt
  have hp : 0 < √(2*s) := by positivity
  have hu : Tendsto (fun i => v i / √(2*k i)) L atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hc.eventually (lt_mem_nhds hp),
      (hc.const_mul b).eventually (gt_mem_nhds (lt_add_one (b * √(2*s)))),
      hv.eventually (eventually_ge_atTop (b * √(2*s)+1))] with i hi hb hh
    exact (le_div_iff₀ hi).mpr (le_trans (le_of_lt hb) hh)
  exact hc.mul (primitive_limit.comp hu)

end ThreeBody.Release.Power
