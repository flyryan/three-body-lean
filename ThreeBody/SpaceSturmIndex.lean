module

public import ThreeBody.SpaceSturmGerm

/-! # Signed remainder sequences and local cancellation. -/
@[expose] public section
noncomputable section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

/-- Adjacent products in a signed remainder sequence. -/
def adjacent : List ℝ[X] → List ℝ[X]
  | [] => []
  | [_] => []
  | p::q::ps => p*q::adjacent (q::ps)

def chain (p q : ℝ[X]) := adjacent (sturmSeq p q)

def localIndex (x : ℝ) (p q : ℝ[X]) := ((chain p q).map (jump x)).sum

variable {p q : ℝ[X]} {x : ℝ}

lemma chain_step (hp : p≠0) (hq : q≠0) :
    chain p q=p*q::chain q (-p%q) := by
  unfold chain
  rw [sturmSeq_cons hp,sturmSeq_cons hq,adjacent]

lemma index_zero_left (q : ℝ[X]) (x : ℝ) : localIndex x 0 q=0 := by
  simp [localIndex,chain,adjacent]

lemma index_zero_right (p : ℝ[X]) (x : ℝ) : localIndex x p 0=0 := by
  by_cases h : p=0 <;> simp [localIndex,chain,sturmSeq_zero_right,h,adjacent]

lemma index_step (x : ℝ) (hp : p≠0) :
    localIndex x p q=jump x (p*q)+localIndex x q (-p%q) := by
  by_cases hq : q=0
  · simp [hq,index_zero_left,index_zero_right,jump,before_zero]
  rw [localIndex,chain_step hp hq,List.map_cons,List.sum_cons]
  rfl

/-- The first term carries the whole change if its denominator vanishes.
Otherwise the two adjacent contributions at any intermediate zero cancel. -/
theorem regular (p q : ℝ[X]) (h : eval x p≠0 ∨ eval x q≠0) :
    localIndex x p q=if eval x p=0 then jump x (p*q) else 0 := by
  induction p,q using Polynomial.sturmSeq.induct with
  | case1 q =>
    simp [jump,index_zero_left,before_zero]
  | case2 p q hp ih =>
    rw [index_step x hp]
    by_cases hq : eval x q=0
    · have hb := h.resolve_right (not_not.mpr hq)
      have hu : eval x (-p%q)≠0 := by
        rw [eval_mod_eq_self_of_root hq,eval_neg]
        exact neg_ne_zero.mpr hb
      rw [ih (Or.inr hu),ite_eq_left hq,ite_eq_right hb]
      exact jump_cancel hb hq
    rw [ih (Or.inl hq),ite_eq_right hq,add_zero]
    split
    · rfl
    rename_i h₀
    exact jump_ne (by rw [eval_mul]; exact mul_ne_zero h₀ hq)

lemma index_coprime_at (q : ℝ[X]) (hp : eval x p≠0) : localIndex x p q=0 := by
  rw [regular p q (Or.inl hp),ite_eq_right hp]

lemma jump_common {r : ℝ[X]} (hr : r≠0) (x : ℝ) (p q : ℝ[X]) :
    jump x (r*p*(r*q))=jump x (p*q) := by
  have h : before x (r*r)=1 := by
    rw [before_mul]
    exact (mul_eq_one_iff_inv_eq₀ (before_ne_zero x hr)).mpr rfl
  rw [show r*p*(r*q)=r*r*(p*q) by ring,jump,jump,signRight_mul,before_mul,
    signRight_mul_self hr,h,one_mul,one_mul]

lemma common_list {r : ℝ[X]} (hr : r≠0) (x : ℝ) (l : List ℝ[X]) :
    (adjacent (l.map (r*·))).map (jump x)=(adjacent l).map (jump x) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    cases l with
    | nil => rfl
    | cons q l =>
      rw [List.map_cons,List.map_cons,adjacent,adjacent,List.map_cons,List.map_cons,
        jump_common hr]
      exact congrArg (List.cons _) ih

theorem index_factor {r : ℝ[X]} (hr : r≠0) (x : ℝ) (p q : ℝ[X]) :
    localIndex x (r*p) (r*q)=localIndex x p q := by
  unfold localIndex chain
  rw [sturmSeq_mul_left hr,common_list hr]

end ThreeBody.Space.RootSigns
