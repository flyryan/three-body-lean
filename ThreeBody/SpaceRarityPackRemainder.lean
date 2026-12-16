module

public import ThreeBody.SpaceRarityPackProduct

/-! # A masked integer quotient certifies agreement in characteristic p -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Pack
open Polynomial
variable {a b c h k n m p j : ℕ}

def limit : ℕ := 2047
def margin : ℕ := 68719476735

/-- A remainder check after a packed operation. The integer quotient
is masked to rule out any borrowing or carrying between slots. -/
def agrees (p a b : ℕ) :=
  let q := (a-b)/p
  (a == b+p*q) && passes margin 4096 q

variable {K : Type} [Field K] {x u v : K}

lemma Represents.grow {l : ℕ} (h₁ : h≤k) (h₂ : n≤l)
    (ha : Represents x h n a u) : Represents x k l a u := by
  obtain ⟨P,hp,hq,he,hu⟩ := ha
  exact ⟨P,fun i => (hp i).trans h₁,hq.trans h₂,he,hu⟩

lemma Represents.match [CharP K p] (ha : Represents x h n a u) (hb : Represents x limit m b v)
    (hp : p≤limit) (hh : h<base) (he : agrees p a b=true) : u=v := by
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at he
  have hq := signify x (show margin<base by decide) he.2
  have hu := ha.same (hb.plus (hq.scale p)) hh (by unfold limit base margin at *;omega) he.1
  simpa only [CharP.cast_eq_zero (R:=K) p,zero_mul,add_zero] using hu

/-- A small coefficient vector with a uniform bound on degree. -/
def SmallRow (x : K) (a : ℕ) (v : K) := Represents x limit limit a v

lemma input (x : K) (hn : n≤limit) (ha : passes limit n a=true) :
    SmallRow x a (value x n a) :=
  (signify x (by decide) ha).grow le_rfl hn

lemma mono (x : K) (hn : n≤limit) : SmallRow x (base^n) (x^n) := by
  refine ⟨X^n,?_,by rw [natDegree_X_pow];exact hn,by simp,by simp⟩
  intro i
  rw [coeff_X_pow]
  split <;> decide

lemma small_const (x : K) (hk : k≤limit) : SmallRow x k (k:K) := by
  refine ⟨C k,?_,by simp,by simp,by simp⟩
  intro i
  rw [coeff_C]
  split
  · exact hk
  exact Nat.zero_le _

lemma row_zero (x : K) : SmallRow x 0 0 := by simpa using small_const x (k:=0) (by decide)
lemma row_one (x : K) : SmallRow x 1 1 := by simpa using small_const x (k:=1) (by decide)

theorem verify_product [CharP K p] (hp : p≤limit)
    (ha : SmallRow x a u) (hb : SmallRow x b v)
    (hc : SmallRow x c 0) (hd : passes limit limit h=true)
    {y : K} (hj : SmallRow x j y) (he : agrees p (a*b+c*h) j=true) : u*v=y := by
  have hh := input x (n:=limit) le_rfl hd
  unfold SmallRow at ha hb hc hh hj
  have hu := ((ha.product hb).plus (hc.product hh)).match hj hp (by decide) he
  simpa only [zero_mul,add_zero] using hu

end Pack

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
