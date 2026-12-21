module

public import LineSign.Recover

@[expose] public section
noncomputable section
namespace LineSign
open EqualStep.Pack Finset
variable {d h n : ℕ} {ι : Type} [Fintype ι] {a : ι→ℤ} {k : ι→ℕ}

lemma regroup {R : Type} [Ring R] (f : ℕ→R) (a : ι→ℤ) (k : ι→ℕ) :
    ∑ i,(a i:R)*f (k i) = ∑ j ∈ univ.image k, (bucket a k j:R)*f j := by
  have s : ∀ i ∈ univ,k i ∈ univ.image k:=fun i hi=>mem_image_of_mem k hi
  rw [←sum_fiberwise_of_maps_to s]
  refine sum_congr rfl fun j _ => ?_
  have t : (bucket a k j:R)=∑ i ∈ univ with k i=j,(a i:R) := by
    rw [←Int.cast_sum,sum_filter];rfl
  rw [t,sum_mul]
  exact sum_congr rfl fun i h=>by rw [(mem_filter.mp h).2]

lemma positive (m : clear d h n=true) (w : ∑ i,|a i| < 2^d)
    (e : ∑ i,a i*((2^(d+1) : ℕ):ℤ)^(k i)=(n:ℤ)) (nz : n≠0)
    {f : ℕ→ℝ} (p : ∀ i,0<f i) : 0<∑ i,(a i:ℝ)*f (k i) := by
  have g (i : ℕ) : 0≤bucket a k i:=by rw [recover m w e]; positivity
  have j : ∃ t∈univ.image k,bucket a k t≠0:=by
    by_contra! z
    apply nz
    have q:=regroup (fun t=>((2^(d+1):ℕ):ℤ)^t) a k
    simp only [Int.cast_id] at q
    rw [q,sum_eq_zero (fun i hi=>by rw [z i hi,zero_mul])] at e
    omega
  rw [regroup]
  refine sum_pos' (fun i _=>mul_nonneg (by exact_mod_cast g i) (p i).le) ?_
  obtain ⟨t,ht,q⟩:=j
  exact ⟨t,ht,mul_pos (by exact_mod_cast (g t).lt_of_ne q.symm) (p t)⟩

def accepts (d h : ℕ) (v : Wire) : Bool :=
  v.ok && decide (v.weight<(2:ℤ)^d) && decide (0<v.code) && clear d h v.code.toNat

def place (d b : ℕ) : Site := ⟨2^(d+1),[b]⟩

theorem accepts_pos {b : ℕ} {v : Wire} {x y r : ℝ}
    (g : Sound (place d b) [x,y] v r) (m : accepts d h v=true) (a : 0<x) (p : 0<y) :
    0<r := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨l,ι,_,_,c,k,_,w,e,z⟩:=g m.1.1.1
  have ew : ∑ i,c i*((2^(d+1) : ℕ):ℤ)^k i=(v.code.toNat:ℤ):=by
    rw [Int.toNat_of_nonneg m.1.2.le];exact e
  have h₁ : 0<∑ i,(c i:ℝ)*tag [b] [x,y] (k i) :=
    positive m.2 (w.trans_lt m.1.1.2) ew (by omega) (by intro i;simp [tag];positivity)
  change ∑ i,(c i:ℝ)*tag [b] [x,y] (k i) = _ at z
  rw [z] at h₁
  exact pos_of_mul_pos_right h₁ (by positivity)

end LineSign
