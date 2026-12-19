module

public import Horizon.Lift

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {r n : ℕ} {f g : ℝ → ℝ} {p : Deck} {a : ℝ}

def shiftOp (p : Deck) : Deck := fun k => match k with
  | 0 => 0
  | i+1 => p i

lemma Fits.shift (b : Fits f p n) : Fits (fun t => f t / t) (shiftOp p) (n+1) := by
  constructor
  · intro i hi
    cases i with
    | zero => simp [shiftOp]
    | succ i => exact (b.degree i (by omega)).trans (Nat.le_succ _)
  refine Tendsto.congr' ?_ b.rem
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have e : cut (shiftOp p) (n+1) t = cut p n t/t := by
    rw [cut,Finset.sum_range_succ',cut,div_eq_mul_inv (∑ i∈Finset.range (n+1), (p i).eval (Real.log t)/t^i),Finset.sum_mul]
    simp [shiftOp,pow_succ,div_eq_mul_inv,mul_comm,mul_assoc]
  rw [e,pow_succ]
  field_simp

lemma Ready.shift (b : Ready n f) : Ready (n+1) (fun t => f t/t) := by
  obtain ⟨p,e⟩ := b
  exact ⟨_,e.shift⟩

lemma Full.shift (b : Full f) :
    Head (fun t => f t/t) 0 := by
  intro n
  obtain ⟨p,e⟩ := b n
  refine ⟨_,e.shift.down (Nat.le_succ _),fun i z => ?_⟩
  rw [map_zero]
  cases i with
  | zero => simp [shiftOp]
  | succ i => exact coeff_eq_zero_of_natDegree_lt ((e.degree i (by omega)).trans_lt (by omega))

lemma head_log :
    Head (fun t => Real.log t/t) PowerSeries.X := by
  intro n
  let p : Deck := fun i => if i=1 then X else 0
  have u : Fits (fun t => Real.log t/t) p (n+1) := by
    constructor
    · intro i _
      unfold p
      split <;> simp_all
    have e (t : ℝ) : cut p (n+1) t = Real.log t / t := by
      rw [cut,Finset.sum_eq_single_of_mem 1 (by simp)]
      · simp [p]
      · intro i _ z
        simp [p,z]
    simp [Tiny,e]
  refine ⟨_,u.down (Nat.le_succ _),fun i h => ?_⟩
  simp only [p,PowerSeries.coeff_X]
  split <;> simp_all

lemma Ready.keep (b : Ready n f) (z : Tendsto f atTop (𝓝 0))
    (l : Tendsto g atTop (𝓝 a))
    (d : ∀ᶠ t in atTop, HasDerivAt g (f t/t) t) : Ready n g := by
  rcases Nat.eq_zero_or_pos n with e | e
  · subst n; exact ready_zero l
  obtain ⟨p,fp⟩ := b
  obtain ⟨c,h⟩ := fp.lift (r:=0) (by simp [fp.origin z]) (by omega) (by simpa using d)
  have u := h.down (le_refl n)
  simp only [pow_zero,one_mul] at u
  have v : Ready n (fun t => g t - c) := ⟨_,u⟩
  simpa only [sub_add_cancel] using v.add (ready_const n c)

lemma Head.keep (b : Head f 0) (l : Tendsto g atTop (𝓝 a))
    (d : ∀ᶠ t in atTop, HasDerivAt g (f t/t) t) : Head g (PowerSeries.C a) := by
  have z : Tendsto f atTop (𝓝 0) := by simpa using b.lim
  intro n
  obtain ⟨p,fp,k⟩ := b (n+1)
  obtain ⟨c,h⟩ := fp.lift (r:=0) (by simp [fp.origin z]) (by omega) (by simpa using d)
  obtain ⟨q,cq,v⟩ := head_const c n
  have y := (h.down (Nat.le_succ _)).plus cq
  simp only [pow_zero,one_mul,sub_add_cancel] at y
  refine ⟨_,y,fun i hi => ?_⟩
  rw [PowerSeries.coeff_C]
  by_cases e : i=0
  · subst i
    exact (tendsto_nhds_unique y.value l).trans (by simp)
  have w : (p i).natDegree < i := by
    apply lt_of_le_of_ne (fp.degree i (by omega))
    intro he
    have r := k i (by omega)
    have z₁ : (p i).leadingCoeff = 0 := by rw [← coeff_natDegree,he,r,map_zero]
    rw [leadingCoeff_eq_zero] at z₁
    rw [z₁,natDegree_zero] at he
    exact e he.symm
  rw [ite_eq_right e,coeff_add,v i hi,PowerSeries.coeff_C,ite_eq_right e,add_zero]
  exact coeff_eq_zero_of_natDegree_lt ((primitive_degree _ _).trans_lt w)

end Horizon
