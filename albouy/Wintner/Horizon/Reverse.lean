module

public import Horizon.Trend

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {q v g : ℝ → ℝ} {B D : ℝ}

lemma from_end (l : Tendsto q atTop (𝓝 0)) (r : Tendsto g atTop (𝓝 0))
    (d : ∀ t ≥ B, ∃ a b : ℝ, HasDerivAt q a t ∧ HasDerivAt g b t ∧ |a|≤b)
    {x : ℝ} (p : B≤x) : |q x| ≤ -g x := by
  have k := (l.sub_const (q x)).abs.sub (r.sub_const (g x))
  have w := le_of_tendsto k (b:=0) <|
    (eventually_ge_atTop x).mono fun _ e => sub_nonpos.mpr (difference d p e)
  simpa only [zero_sub,abs_neg,sub_nonpos] using w

lemma two_steps (b : 0<B) (s : 0≤D) (d : ∀ t ≥ B, HasDerivAt q (v t) t)
    (e : ∀ t ≥ B, ∃ r : ℝ, HasDerivAt v r t ∧ |r|≤D/t^3)
    (l : Tendsto q atTop (𝓝 0)) (k : Tendsto v atTop (𝓝 0)) :
    ∀ t ≥ B, |v t|≤D/t^2 ∧ |q t|≤D/t := by
  have u (t) (h : B≤t) : |v t|≤D/t^2 := by
    have z := tendsto_const_nhds (x:=-D) (f:=atTop (α:=ℝ))
    have w := z.div_atTop (tendsto_pow_atTop (show (2:ℕ)≠0 by decide))
    rw [←neg_neg (D/t^2),←neg_div]
    refine from_end k w ?_ h
    intro y r
    have p := b.trans_le r
    obtain ⟨a,f,g⟩ := e y r
    refine ⟨a,2*D/y^3,f,?_,g.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩
    convert (hasDerivAt_const y (-D)).fun_div ((hasDerivAt_id' y).pow 2) (pow_ne_zero 2 p.ne') using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  intro t ht
  refine ⟨u t ht,?_⟩
  rw [←neg_neg (D/t),←neg_div]
  refine from_end l ((tendsto_const_nhds (x:=-D)).div_atTop tendsto_id) ?_ ht
  intro y r
  have p := b.trans_le r
  refine ⟨v y,D/y^2,d y r,?_,u y r⟩
  convert (hasDerivAt_const y (-D)).fun_div (hasDerivAt_id' y) p.ne' using 1
  · rfl
  ring

lemma shrink (u : ℝ → ℝ) (b : 0<B) (r : 2*D≤B)
    (l : ∀ t≥B, 0≤u t) (e : ∀ t≥B, u t ≤ 1)
    (w : ∀ a, 0≤a → (∀ t≥B, u t ≤ a) → ∀ t≥B, u t≤D*a/t) :
    ∀ t≥B, u t=0 := by
  have s (n : ℕ) : ∀ t≥B, u t≤(1/2:ℝ)^n := by
    induction n with
    | zero => simpa using e
    | succ n ih =>
      intro t ht
      have p : 0<t := b.trans_le ht
      refine (w _ (by positivity) ih t ht).trans ?_
      rw [pow_succ,div_le_iff₀ p,mul_assoc,mul_comm D]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  intro t ht
  exact le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num)) (Eventually.of_forall (fun n => s n t ht))) (l t ht)

end Horizon
