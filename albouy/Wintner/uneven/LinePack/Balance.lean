module

public import LineSeries.Five
public import EqualStep.Atoms

@[expose] public section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [CommRing K]

open EqualStep.Pack (bucket carry budget)

/-- Balanced digits of the signed integer, in order of increasing address. -/
def next (B x : ℤ) := (x+B/2)/B
def clean (B : ℤ) : ℕ → ℤ → Bool
  | 0, x => x==0
  | n+1, x =>
      if x==0 then true else
      let y:=next B x
      ((x-y*B)%67==0) && clean B n y

variable {x a b B : ℤ} {n : ℕ}

lemma shift (h : 2*|a|<B) : next B (a+b*B)=b := by
  have g:=abs_nonneg a
  have l:=neg_le_abs a
  have r:=le_abs_self a
  unfold next
  rw [add_right_comm,Int.add_mul_ediv_right _ _ (show B≠0 by omega),
    Int.ediv_eq_zero_of_lt (show 0≤a+B/2 by omega) (by omega),zero_add]

lemma clean_zero (B : ℤ) (n : ℕ) : clean B n 0=true := by
  cases n <;> simp [clean]

lemma cut (h : 2*|a|<B) (w : clean B n (a+b*B)=true) :
    a%67=0 ∧ clean B (n-1) b=true := by
  by_cases e : a+b*B=0
  · have t : B ∣ a:=⟨-b,by linear_combination e⟩
    have p:=abs_nonneg a
    have z : a=0:=Int.eq_zero_of_abs_lt_dvd t (by omega)
    rw [z,zero_add] at e
    rw [z,(mul_eq_zero.mp e).resolve_right (by omega)]
    exact ⟨by decide,clean_zero _ _⟩
  · cases n with
    | zero => simp [clean,e] at w
    | succ n =>
      simp only [clean,beq_iff_eq,e,ite_false,shift h,add_sub_cancel_right,
        Bool.and_eq_true] at w
      exact w

variable {ι : Type} [Fintype ι] {c : ι → ℤ} {k : ι → ℕ}

lemma all_clean (h : 2*(∑ i, |c i|)<B) (w : clean B n (∑ i, c i*B^(k i))=true)
    (m : ℕ) : bucket c k m%67=0 := by
  have bound (j : ℕ) : 2*|bucket c k j|<B := by
    have := budget c k j
    omega
  have step (j : ℕ) (g : clean B (n-j) (carry B c k j)=true) :
      bucket c k j%67=0 ∧ clean B (n-(j+1)) (carry B c k (j+1))=true := by
    rw [EqualStep.Pack.split] at g
    rw [←Nat.sub_sub]
    exact cut (bound j) g
  have every (j : ℕ) : clean B (n-j) (carry B c k j)=true := by
    induction j with
    | zero => simpa [carry] using w
    | succ j ih => exact (step j ih).2
  exact (step m (every m)).1

lemma decode [CharP K 67] (h : 2*(∑ i, |c i|)<B)
    (w : clean B n (∑ i, c i*B^(k i))=true) (v : ℕ → K) :
    ∑ i,(c i:K)*v (k i)=0 := by
  have t : ∀ i ∈ univ, k i ∈ univ.image k := fun i hi=>mem_image_of_mem k hi
  rw [←sum_fiberwise_of_maps_to t]
  refine sum_eq_zero fun m _=>?_
  have j : ∑ i ∈ univ with k i=m,(c i:K)=0 := by
    rw [←Int.cast_sum,sum_filter]
    exact (CharP.intCast_eq_zero_iff K 67 (bucket c k m)).mpr
      (Int.dvd_of_emod_eq_zero (all_clean h w m))
  rw [←zero_mul (v m),←j,sum_mul]
  exact sum_congr rfl fun i hi=>by rw [(mem_filter.mp hi).2]

end LinePack
