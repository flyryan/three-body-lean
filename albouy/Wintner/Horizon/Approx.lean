module

public import Horizon.Small
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

abbrev Deck := ℕ → ℝ[X]

def cut (p : Deck) (n : ℕ) (t : ℝ) := ∑ i ∈ Finset.range (n+1), (p i).eval (Real.log t) / t^i

structure Fits (f : ℝ → ℝ) (p : Deck) (n : ℕ) : Prop where
  degree : ∀ i ≤ n, (p i).natDegree ≤ i
  rem : Tiny n (fun t => f t - cut p n t)

def Ready (n : ℕ) (f : ℝ → ℝ) := ∃ p, Fits f p n
def Full (f : ℝ → ℝ) := ∀ n, Ready n f
def Head (f : ℝ → ℝ) (s : PowerSeries ℝ) := ∀ n, ∃ p, Fits f p n ∧
  ∀ i ≤ n, (p i).coeff i = PowerSeries.coeff i s

variable {n m : ℕ} {p q : Deck} {f g : ℝ → ℝ}

lemma cut_congr (h : ∀ i ≤ n, p i=q i) (t : ℝ) : cut p n t=cut q n t := by
  unfold cut
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

lemma cut_next (p : Deck) (n : ℕ) (t : ℝ) :
    cut p (n+1) t=cut p n t+(p (n+1)).eval (Real.log t)/t^(n+1) :=
  Finset.sum_range_succ _ _

lemma Fits.prefix (h : Fits f p (n+1)) : Fits f p n := by
  refine ⟨fun i e => h.degree i (by omega), ?_⟩
  have r := (h.rem.desc (Nat.le_succ _)).add (late n.lt_succ_self (p (n+1)))
  exact r.congr (Eventually.of_forall fun t => by dsimp only;rw [cut_next];abel)

lemma Fits.down (h : Fits f p n) (k : m ≤ n) : Fits f p m := by
  induction n, k using Nat.le_induction with
  | base => exact h
  | succ k hk ih => exact ih h.prefix

lemma Fits.value (h : Fits f p n) : Tendsto f atTop (𝓝 ((p 0).coeff 0)) := by
  have u := (h.down (Nat.zero_le n)).rem.lim
  have eq := eq_C_of_natDegree_le_zero (h.degree _ (Nat.zero_le _))
  have e (t : ℝ) : cut p 0 t = (p 0).coeff 0 := by
    unfold cut;rw [zero_add,Finset.sum_range_one,pow_zero,div_one];exact (congrArg
      (fun z : ℝ[X] => z.eval (Real.log t)) eq).trans eval_C
  simpa only [e,sub_add_cancel,zero_add] using u.add_const ((p 0).coeff 0)

lemma Fits.model (h : Fits f p n) : Tendsto (cut p n) atTop (𝓝 ((p 0).coeff 0)) := by
  simpa using h.value.sub h.rem.lim

lemma Fits.unique (h : Fits f p n) (k : Fits f q n) : ∀ i ≤ n, p i=q i := by
  induction n with
  | zero =>
    intro i w
    have z : i=0 := by omega
    subst i
    exact (eq_C_of_natDegree_le_zero (h.degree 0 le_rfl)).trans
      ((congrArg C (tendsto_nhds_unique h.value k.value)).trans
        (eq_C_of_natDegree_le_zero (k.degree 0 le_rfl)).symm)
  | succ n ih =>
    intro i w
    have b := ih h.prefix k.prefix
    rcases Nat.eq_or_lt_of_le w with e | e
    · subst i
      apply sub_eq_zero.mp
      refine poly_zero ((show Tendsto _ _ _ from k.rem.sub h.rem).congr' ?_)
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [eval_sub,cut_next,cut_next,cut_congr b]
      field_simp
      ring
    exact b i (Nat.le_of_lt_succ e)

lemma Ready.down (h : Ready n f) (k : m≤n) : Ready m f := by
  obtain ⟨p,u⟩ := h
  exact ⟨p,u.down k⟩

end Horizon
