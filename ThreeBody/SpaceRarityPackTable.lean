module

public import ThreeBody.SpaceRarityPackRemainder

/-! # Packed powers and their action on a coefficient vector -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Pack
open Polynomial
variable {a b c h k n m p j : ℕ}

/-- Each entry is the packed value followed by a reduction witness. -/
abbrev Step := ℕ × ℕ

def ladder (p n m h a : ℕ) : List Step → Bool
  | [] => true
  | (v,q)::l => passes limit n v && passes limit limit q &&
    agrees p (a*h + m*q) v && ladder p n m h v l

def seed (p n m h q : ℕ) :=
  passes limit n h && passes limit limit q && agrees p (1*base^p + m*q) h

variable {K : Type} [Field K]

def Powers (p : ℕ) (x : K) : K → List ℕ → Prop
  | _,[] => True
  | z,v::l => SmallRow x v z ∧ Powers p x (z*x^p) l

variable [CharP K p] {x z : K}

lemma seed_ok {q : ℕ} (hp : p≤limit) (hn : n≤limit)
    (hm : SmallRow x m 0) (ok : seed p n m h q=true) : SmallRow x h (x^p) := by
  simp only [seed,Bool.and_eq_true] at ok
  have hh := input x hn ok.1.1
  have he := verify_product hp (row_one x) (mono x hp) hm ok.1.2 hh ok.2
  rw [one_mul] at he
  rwa [he]

lemma ladder_ok {l : List Step} (hp : p≤limit) (hn : n≤limit)
    (hm : SmallRow x m 0) (hh : SmallRow x h (x^p))
    (ha : SmallRow x a z) (ok : ladder p n m h a l=true) :
    Powers p x z (a::l.map Prod.fst) := by
  induction l generalizing a z with
  | nil => exact ⟨ha,trivial⟩
  | cons u l ih =>
    obtain ⟨v,q⟩ := u
    simp only [ladder,Bool.and_eq_true] at ok
    have hv := input x hn ok.1.1.1
    have he := verify_product hp ha hh hm ok.1.1.2 hv ok.1.2
    have hw : SmallRow x v (z*x^p) := by rwa [he]
    exact ⟨ha,ih hw ok.2⟩

def action : List ℕ → ℕ → ℕ
  | [],_ => 0
  | u::l,a => a%base*u + action l (a/base)

omit [CharP K p] in
lemma action_ok {l : List ℕ} (hl : Powers p x z l) (ha : passes limit l.length a=true) :
    Represents x (l.length*(limit*limit)) limit (action l a) (z*value (x^p) l.length a) := by
  induction l generalizing z a with
  | nil =>
    simp only [List.length_nil,action,zero_mul,value,read,eval₂_zero,mul_zero]
    exact ⟨0,fun i => by simp,by simp,by simp,by simp⟩
  | cons b l ih =>
    obtain ⟨hb,ht⟩ := hl
    have hq : limit<base := by decide
    have h₁ : Represents x (limit*limit) limit (a%base*b) (((a%base:ℕ):K)*z) :=
      (Represents.scale _ hb).grow (Nat.mul_le_mul_right _ (front hq ha)) le_rfl
    have h₂ := ih ht (rest hq ha)
    rw [List.length_cons,action]
    have he : z*value (x^p) (l.length+1) a =
        ((a%base:ℕ):K)*z+(z*x^p)*value (x^p) l.length (a/base) := by
      simp only [value,read,eval₂_add,eval₂_C,Nat.coe_castRingHom,eval₂_mul,eval₂_X]
      ring
    rw [he,Nat.succ_mul,add_comm (l.length*(limit*limit))]
    simpa only [max_self] using h₁.plus h₂

end Pack

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
