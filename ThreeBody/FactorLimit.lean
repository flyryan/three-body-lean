module

public import ThreeBody.FactorRange

/-! # The exact limiting ratio is approached as the third mass tends to zero -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Sundman
variable {M : Masses} {a b c h : ℝ}

namespace TimeFactors

def small (s : ℝ) (hs : 0 < s) : Masses := ⟨1,1,s,1,one_pos,one_pos,hs,one_pos⟩

def side (s : ℝ) := (1+2*s)/(2+s)
def k (s : ℝ) := (1+2*s)*√(side s)
def prior (s : ℝ) := √2*(term 1 1+term 1 s+term 1 s)

lemma k_small (hs : 0 < a) : kappa (small a hs) = k a := by
  have hw : Sundman.weight (small a hs) = side a := by
    simp only [Sundman.weight,small,Masses.total,one_mul,← add_div,side]
    ring_nf
  rw [kappa,hw,k]
  change 1*(1+1+a)*side a*√(side a) = _
  unfold side
  have : 0 < 2+a := by positivity
  rw [show (1:ℝ)+1+a=2+a by ring,one_mul,mul_div_cancel₀ _ this.ne']

lemma limit_ratio : Tendsto (fun s => prior s / k s) (𝓝[>] 0) (𝓝 (√2)) := by
  have hs : ContinuousAt side 0 := by unfold side;fun_prop (disch := norm_num)
  have hk : ContinuousAt k 0 := by unfold k;fun_prop
  have hp : ContinuousAt prior 0 := by unfold prior term;fun_prop (disch := norm_num)
  have hn : k 0 = 1/√2 := by simp [k,side]
  have he : prior 0 = 1 := by
    have h₂ : 0 < √2 := by positivity
    norm_num [prior,term]
  have hx : prior 0 / k 0 = √2 := by rw [he,hn,one_div,one_div,inv_inv]
  rw [← hx]
  exact (hp.div hk (by rw [hn];positivity)).continuousWithinAt

theorem near_limit (hc : c < √2) (hh : 0 < h) :
    ∃ M : Masses, c*spanBound M h < tsygvintsev M h := by
  obtain ⟨s,hs,he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (limit_ratio.eventually (lt_mem_nhds hc))).exists
  let M := small s hs
  have hk : c*kappa M < M.G*√2*sigma M := by
    have hp := kappa_pos M
    rw [k_small hs] at hp
    rw [k_small hs]
    rw [show M.G=1 by rfl,one_mul]
    exact (lt_div_iff₀ hp).mp he
  refine ⟨M,?_⟩
  rw [tsygvintsev,spanBound,← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  linarith only [mul_lt_mul_of_pos_left hk pi_pos]

end TimeFactors

end ThreeBody.Release
