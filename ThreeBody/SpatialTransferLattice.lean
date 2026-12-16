module

public import ThreeBody.SpatialTransferShare

/-! # Every sufficiently fine grid samples opposite sides of the transition -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

def part (n i : ℕ) : ℝ := (i:ℝ)/n
def roundDown (s : ℝ) (n : ℕ) := part n ⌊n*s⌋₊

lemma down (hs : 0<s) : Tendsto (roundDown s) atTop (𝓝 s) := by
  rw [Metric.tendsto_nhds]
  intro e he
  have he' := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually_lt_const he
  filter_upwards [eventually_gt_atTop (0:ℕ),he'] with n hn hx
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have h₁ : roundDown s n≤s := by
    rw [roundDown,part,div_le_iff₀ hp]
    linarith only [Nat.floor_le (mul_pos hp hs).le]
  have h₂ : s-1/(n:ℝ)<roundDown s n := by
    rw [roundDown,part]
    rw [mul_comm (n:ℝ) s]
    field_simp
    linarith only [Nat.lt_floor_add_one (s*(n:ℝ))]
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith only [h₂,hx]

lemma grid (h : Best k) (hq : onset k<q) :
    ∀ᶠ n in atTop, 0<n ∧ ∃ i j, i<j ∧ Room (part n i) ∧ Room (part n j) ∧
      edge (part n i)<q ∧ q<edge (part n j) := by
  obtain ⟨s,t,hs,ht,hst,hu,hv⟩ := two_points h hq
  have f := down hs.pos
  have g := down ht.pos
  have fe := (edge_cont hs).tendsto.comp f
  have ge := (edge_cont ht).tendsto.comp g
  filter_upwards [eventually_gt_atTop (0:ℕ),f.eventually_lt g hst,
    f.eventually (Ioo_mem_nhds hs.1 hs.2),g.eventually (Ioo_mem_nhds ht.1 ht.2),
    fe.eventually_lt_const hu,ge.eventually_const_lt hv] with n hn ho hl hr h₁ h₂
  refine ⟨hn,⌊n*s⌋₊,⌊n*t⌋₊,?_,hl,hr,h₁,h₂⟩
  unfold roundDown part at ho
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<n)).mp ho

lemma chain (f : ℕ → ℝ) (hij : i≤j) (hi : f i≤q) (hj : q<f j) :
    ∃ n, i≤n ∧ n+1≤j ∧ f n≤q ∧ q<f (n+1) := by
  induction j, hij using Nat.le_induction with
  | base => exact (hi.not_gt hj).elim
  | succ j hij ih =>
    rcases le_or_gt (f j) q with he|he
    · exact ⟨j,hij,le_rfl,he,hj⟩
    obtain ⟨n,hn,hj',a,b⟩ := ih he
    exact ⟨n,hn,hj'.trans (Nat.le_succ _),a,b⟩

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
