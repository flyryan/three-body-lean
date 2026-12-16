module

public import ThreeBody.SpaceSturmArithmetic

/-! # Filtering a signed root count -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

/-- Conditions on a single real value at a candidate. -/
inductive Rule
  | positive
  | nonnegative
  | vanish

namespace Rule

def test : Rule → ℝ → Prop
  | positive,y => 0<y
  | nonnegative,y => 0≤y
  | vanish,y => y=0

/-- Twice the signed count on the retained part, in terms of
the old signed counts weighted by 1, the test, and its square. -/
def twice : Rule → ℤ → ℤ → ℤ → ℤ
  | positive,_,u,v => u+v
  | nonnegative,s,u,v => 2*s+u-v
  | vanish,s,_,v => 2*(s-v)

lemma twice_sign (r : Rule) (z y : ℝ) [Decidable (r.test y)] :
    r.twice (sign z : ℤ) (sign (z*y) : ℤ) (sign (z*y*y) : ℤ) =
    2*(if r.test y then (sign z : ℤ) else 0) := by
  simp only [sign_mul]
  rcases lt_trichotomy y 0 with h|h|h
  · have hp := not_lt_of_ge h.le
    have hn := not_le_of_gt h
    rw [sign_neg h]
    cases r <;> cases sign z <;> simp [test,h.ne,hp,hn] <;> decide
  · subst y
    cases r <;> cases sign z <;> simp [test] <;> decide
  rw [sign_pos h]
  cases r <;> cases sign z <;> simp [test,h,h.le,h.ne'] <;> decide

lemma combine (r : Rule) {S : Finset ℝ} (z y : ℝ → ℝ)
    [DecidablePred (fun x => r.test (y x))] :
    r.twice (∑ x ∈ S, (sign (z x) : ℤ)) (∑ x ∈ S, (sign (z x*y x) : ℤ))
      (∑ x ∈ S, (sign (z x*y x*y x) : ℤ)) / 2 =
      ∑ x ∈ S with r.test (y x), (sign (z x) : ℤ) := by
  rw [Finset.sum_filter]
  have h := Finset.sum_congr (s₁:=S) rfl fun x _ => twice_sign r (z x) (y x)
  rw [←Finset.mul_sum] at h
  rw [←Int.mul_ediv_cancel_left (∑ x ∈ S, if r.test (y x) then (sign (z x) : ℤ) else 0)
    (by decide : (2:ℤ)≠0),←h]
  cases r <;> simp only [twice,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]

end Rule

end ThreeBody.Space.RootSigns
