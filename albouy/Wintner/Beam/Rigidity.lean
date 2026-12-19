module

public import Beam.Inward

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Chords Finset
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}

lemma peak (p : ∀ i,0<m i) (a : Ordered X Y)
    (b : ∀ j,X j-X i≤Y j-Y i) : drive m Y i≤drive m X i := by
  apply sum_le_sum
  intro t _
  by_cases e : t=i
  · simp [e]
  exact mul_le_mul_of_nonneg_left (descend (a t i e) (b t)) (p t).le

lemma rigid (p : ∀ i,0<m i) (a : Ordered X Y) (g : Pulls m X r) (f : Pulls m Y r)
    (e : r<0) (i j : ι) : X i-X j=Y i-Y j := by
  have ne : (univ : Finset ι).Nonempty := ⟨i,mem_univ _⟩
  obtain ⟨c,_,d⟩ := exists_max_image univ (fun t=>X t-Y t) ne
  obtain ⟨b,_,h⟩ := exists_min_image univ (fun t=>X t-Y t) ne
  have k : drive m Y c≤drive m X c :=
    peak p a (fun t=>by linarith [d t (mem_univ _)])
  have z : Ordered Y X := fun i j e => (a i j e).imp And.symm And.symm
  have l : drive m X b≤drive m Y b :=
    peak p z (fun t=>by linarith [h t (mem_univ _)])
  have q := sub_le_sub k l
  rw [g c b,f c b] at q
  have a₁ : X c-X b≤Y c-Y b := le_of_not_gt fun u => (not_lt.mpr q) (mul_lt_mul_of_neg_left u e)
  linarith [d i (mem_univ _),h j (mem_univ _),d j (mem_univ _),h i (mem_univ _)]

lemma scale_pull (f : Pulls m Y s) {v : ℝ} (t : 0<v) (e : v^3*r=s) :
    Pulls m (v • Y) r := by
  have a (i : ι) : drive m (v • Y) i=(v^2)⁻¹ * drive m Y i := by
    rw [drive,drive,Finset.mul_sum]
    refine sum_congr rfl fun j _=>?_
    simp only [kick,Pi.smul_apply,smul_eq_mul,←mul_sub,abs_mul,abs_of_pos t,mul_inv_rev]
    field_simp
  intro i j
  rw [a,a,←mul_sub,f,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,←e]
  field_simp

lemma moulton (p : ∀ i,0<m i) (a : Ordered X Y) (g : Pulls m X r) (f : Pulls m Y s)
    (d : X i<X j) :
    ∃ v : ℝ, 0<v ∧ ∀ i j, X i-X j=v*(Y i-Y j) := by
  have e := inward p g d
  have u : Y i<Y j := by
    rcases a i j (fun e => d.ne (congrArg X e)) with t|t
    · exact False.elim ((not_lt.mpr d.le) (sub_pos.mp t.1))
    exact sub_neg.mp t.2
  have z := inward p f u
  let v := (s/r)^(1/(3:ℝ))
  have l : 0<s/r := div_pos_of_neg_of_neg z e
  have t : 0<v := Real.rpow_pos_of_pos l _
  have k : v^3*r=s := by
    have k := Real.rpow_inv_natCast_pow l.le (show (3:ℕ)≠0 by decide)
    norm_num only [Nat.cast_ofNat] at k
    exact (congrArg (·*r) k).trans (div_mul_cancel₀ _ e.ne)
  have b : Ordered X (v • Y) := by
    intro i j e
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sub]
    exact (a i j e).imp (fun h=>⟨h.1,mul_pos t h.2⟩)
      (fun h=>⟨h.1,mul_neg_of_pos_of_neg t h.2⟩)
  refine ⟨v,t,fun i j=>?_⟩
  simpa only [Pi.smul_apply,smul_eq_mul,mul_sub] using rigid p b g (scale_pull f t k) e i j

end Beam
