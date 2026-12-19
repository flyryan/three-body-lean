module

public import Horizon.Product

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {n : ℕ} {p q : Deck} {f g : ℝ → ℝ} {s t : PowerSeries ℝ}

lemma Fits.change (h : Fits f p n) (k : Tiny n (fun x => g x - f x)) : Fits g p n :=
  ⟨h.degree,(k.add h.rem).congr <| Eventually.of_forall fun _ => by dsimp; abel⟩

lemma Fits.plus (a : Fits f p n) (b : Fits g q n) : Fits (fun t => f t + g t) (fun i => p i + q i) n := by
  refine ⟨fun i r => (natDegree_add_le _ _).trans (max_le (a.degree i r) (b.degree i r)),
    (a.rem.add b.rem).congr <| Eventually.of_forall fun x => ?_⟩
  simp only [cut,eval_add,add_div,Finset.sum_add_distrib]
  abel

lemma Fits.minus (a : Fits f p n) (b : Fits g q n) : Fits (fun t => f t - g t) (fun i => p i - q i) n := by
  refine ⟨fun i r => (natDegree_sub_le _ _).trans (max_le (a.degree i r) (b.degree i r)),
    (a.rem.sub b.rem).congr <| Eventually.of_forall fun x => ?_⟩
  simp only [cut,eval_sub,sub_div,Finset.sum_sub_distrib]
  abel

theorem Head.exists_head (a : Full f) : ∃ s, Head f s := by
  choose p k using a
  refine ⟨PowerSeries.mk fun i => (p i i).coeff i, fun n => ⟨p n,k n,fun i l => ?_⟩⟩
  rw [PowerSeries.coeff_mk,((k n).down l).unique (k i) i le_rfl]

lemma Head.full (a : Head f s) : Full f := fun n => by
  obtain ⟨p,h,_⟩ := a n
  exact ⟨p,h⟩

lemma Head.unique (a : Head f s) (b : Head f t) : s=t := by
  ext n
  obtain ⟨p,h,r⟩ := a n
  obtain ⟨q,k,d⟩ := b n
  rw [← r n le_rfl,←d n le_rfl,h.unique k n le_rfl]

lemma Head.lim (a : Head f s) : Tendsto f atTop (𝓝 (PowerSeries.constantCoeff s)) := by
  obtain ⟨p,h,r⟩ := a 0
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,← r 0 le_rfl]
  exact h.value

lemma Head.congr (h : Head f s) (k : f =ᶠ[atTop] g) : Head g s := by
  intro n
  obtain ⟨p,a,b⟩ := h n
  refine ⟨p,⟨a.degree,a.rem.congr ?_⟩,b⟩
  filter_upwards [k] with t ht
  simp only [ht]

lemma Head.add (a : Head f s) (b : Head g t) : Head (fun x => f x+g x) (s+t) := by
  intro n
  obtain ⟨p,h,r⟩ := a n
  obtain ⟨q,k,d⟩ := b n
  exact ⟨_,h.plus k,fun i e => by rw [coeff_add,map_add,r i e,d i e]⟩

lemma Head.sub (a : Head f s) (b : Head g t) : Head (fun x => f x-g x) (s-t) := by
  intro n
  obtain ⟨p,h,r⟩ := a n
  obtain ⟨q,k,d⟩ := b n
  exact ⟨_,h.minus k,fun i e => by rw [coeff_sub,map_sub,r i e,d i e]⟩

lemma Head.mul (a : Head f s) (b : Head g t) : Head (fun x => f x*g x) (s*t) := by
  intro n
  obtain ⟨p,h,r⟩ := a n
  obtain ⟨q,k,d⟩ := b n
  refine ⟨_,h.mul k,fun i e => ?_⟩
  rw [convolution,finsetSum_coeff,PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun u hu => ?_
  have z := Finset.mem_antidiagonal.mp hu
  have v : u.1 ≤ n := by omega
  have w : u.2 ≤ n := by omega
  rw [←z,coeff_mul_add_eq_of_natDegree_le (h.degree _ v) (k.degree _ w),r _ v,d _ w]

lemma head_const (a : ℝ) : Head (fun _ => a) (PowerSeries.C a) := by
  intro n
  let p : Deck := fun i => if i=0 then C a else 0
  refine ⟨p,⟨fun i _ => ?_,?_⟩,fun i _ => ?_⟩
  · unfold p;split <;> simp
  · have q (t : ℝ) : cut p n t = a := by
      rw [cut,Finset.sum_eq_single_of_mem 0 (by simp)]
      · simp [p]
      · intro i _ e
        simp [p,e]
    simp [Tiny,q]
  · simp only [p,PowerSeries.coeff_C]
    split <;> simp_all

end Horizon
