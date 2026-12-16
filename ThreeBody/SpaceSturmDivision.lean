module

public import ThreeBody.SpaceSturmDrop

/-! # Rational quotient and remainder with a fixed division budget. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Row

def division (q : Row) : ℕ → Row → Row × Row
  | 0,p => ([],trim p)
  | n+1,p =>
    if (trim p).length < (trim q).length then ([],trim p)
    else
      let qr := division q n (remove p q)
      (plus (factor p q) qr.1, qr.2)

def qr (p q : Row) := division q (trim p).length p
def rem (p q : Row) := (qr p q).2

variable {p q : Row} {n : ℕ}

lemma divide_ok (hq : realize q≠0) (h : (trim p).length≤n) :
    realize (division q n p).2=realize p%realize q ∧
    realize q*realize (division q n p).1+realize (division q n p).2=realize p := by
  induction n generalizing p with
  | zero =>
    have he := (trim_iff p).mp (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h))
    simp [division,trim_ok,he,realize]
  | succ n ih =>
    rw [division]
    split
    · rename_i hl
      simp [realize,trim_ok,small hq hl]
    rename_i ht
    have hb := remove_lt hq (le_of_not_gt ht)
    obtain ⟨hm,hs⟩ := ih (p:=remove p q) (by omega)
    constructor
    · rw [hm]
      apply mod_eq_of_dvd_sub
      rw [remove_ok]
      exact ⟨-realize (factor p q),by ring⟩
    rw [remove_ok] at hs
    rw [plus_ok,mul_add,add_assoc,hs]
    ring

theorem rem_ok (p : Row) (hq : realize q≠0) : realize (rem p q)=realize p % realize q :=
  (divide_ok hq (le_refl (trim p).length)).1

theorem quotient_ok (p : Row) (hq : realize q≠0) :
    realize (qr p q).1=realize p / realize q := by
  apply mul_left_cancel₀ hq
  refine add_right_cancel (b:=realize p%realize q) ?_
  rw [EuclideanDomain.div_add_mod]
  have h := (divide_ok hq (le_refl (trim p).length)).2
  rw [←rem_ok p hq]
  exact h

lemma degree_rem (p : Row) (hq : realize q≠0) :
    (trim (rem p q)).length < (trim q).length := by
  apply desc
  rw [rem_ok p hq]
  exact degree_mod_lt _ hq

theorem rem_eval {x : ℝ} (hq : eval x (realize q)=0) (h : realize q≠0) (p : Row) :
    eval x (realize (rem p q))=eval x (realize p) := by
  rw [rem_ok p h,eval_mod_eq_self_of_root hq]

end Row

end ThreeBody.Space.RootSigns
