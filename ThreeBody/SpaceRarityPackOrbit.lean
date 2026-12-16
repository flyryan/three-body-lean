module

public import ThreeBody.SpaceRarityPackModulus

/-! # Certifying the return and the exact prime period -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Pack
open Polynomial
variable {a b c h k n m p j : ℕ}

open Function

def invert (p m h a b : ℕ) :=
  passes limit limit a && passes limit limit b &&
    agrees p ((h+(p-1)*base)*a+m*b) 1

/-- The assertion is parametric in the starting element. Its verification
is split into bounded segments to keep the kernel's memory use small. -/
def Segment (p n : ℕ) (ts : List ℕ) (a b j : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [CharP K p] (x : K), Powers p x 1 ts →
    (fun y : K => y^p)^[j] (value x n a) = value x n b

theorem segment {l : List ℕ} {ts : List ℕ} (hp : p.Prime) (h₁ : p≤limit) (h₂ : n≤limit)
    (hl : ts.length=n) (ha : passes limit n a=true) (hj : l.length=j)
    (ok : route p n ts a b l=true) : Segment p n ts a b j := by
  intro K _ _ x ht
  subst j
  exact travel hp h₁ h₂ ht hl ha ok

theorem Segment.thenStep {ts : List ℕ} (h : Segment p n ts a b j) (g : Segment p n ts b c k) :
    Segment p n ts a c (j+k) := by
  intro K _ _ x ht
  rw [Nat.add_comm,iterate_add_apply,h x ht,g x ht]

variable {K : Type} [Field K] [CharP K p] {x : K}

lemma distinct (hp : 0<p) (h₁ : p≤limit) (hm : SmallRow x m 0) (hh : SmallRow x h (x^p))
    (hv : invert p m h a b=true) : x^p ≠ x := by
  simp only [invert,Bool.and_eq_true] at hv
  have ha := input x (n:=limit) le_rfl hv.1.1
  have hb := input x (n:=limit) le_rfl hv.1.2
  have hx : SmallRow x base x := by simpa using mono x (n:=1) (by decide)
  have hc : ((p-1:ℕ):K) = -1 := by
    rw [Nat.cast_sub hp,Nat.cast_one,CharP.cast_eq_zero (R:=K) p,zero_sub]
  have hs : Represents x (limit*limit) limit ((p-1)*base) (-x) := by
    have ht := Represents.scale (p-1) hx
    rw [hc,neg_one_mul] at ht
    exact ht.grow (Nat.mul_le_mul_right _ (by omega)) le_rfl
  unfold SmallRow at *
  have he := (((hh.plus hs).product ha).plus (hm.product hb)).match (row_one x) h₁
    (by decide) hv.2
  intro heq
  rw [heq,add_neg_cancel,zero_mul,zero_mul,zero_add] at he
  exact zero_ne_one he

theorem returns {l : List Step} {q : ℕ} (h₁ : p≤limit) (h₂ : n≤limit)
    (hm : SmallRow x m 0) (ho : basis p n m h q l=true)
    (ht : passes limit n base=true) (hs : Segment p n (table l) base base j) :
    (fun y : K => y^p)^[j] x=x := by
  have he := hs x (table_ok h₁ h₂ hm ho).1
  rwa [start x h₂ ht] at he

theorem period {l : List Step} {q : ℕ} (hp : p.Prime) (h₁ : p≤limit) (h₂ : n≤limit)
    (hj : j.Prime) (hm : SmallRow x m 0) (ho : basis p n m h q l=true)
    (ht : passes limit n base=true) (hs : Segment p n (table l) base base j)
    (hv : invert p m h a b=true) : minimalPeriod (fun y : K => y^p) x=j := by
  have hr : IsPeriodicPt (fun y : K => y^p) j x := returns h₁ h₂ hm ho ht hs
  rcases (Nat.dvd_prime hj).mp hr.minimalPeriod_dvd with hu|hu
  · have he := isPeriodicPt_minimalPeriod (fun y : K => y^p) x
    rw [hu] at he
    exact (distinct hp.pos h₁ hm (table_ok h₁ h₂ hm ho).2.2 hv he).elim
  exact hu

end Pack

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
