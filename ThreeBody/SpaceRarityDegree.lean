module

public import ThreeBody.SpaceRarityScale
public import ThreeBody.SpatialTurningLimits

/-! # A degree bound in both coordinates -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Polynomial Turning

/-- Simultaneously bound the total degree and the degree in y. -/
structure Size (p : ℝ[X][X]) (a b : ℕ) : Prop where
  total : Grade p a
  single : p.natDegree ≤ b

namespace Size

variable {p q : ℝ[X][X]} {a b c d : ℕ}

lemma add (hp : Size p a b) (hq : Size q c d) :
    Size (p+q) (max a c) (max b d) :=
  ⟨hp.total.add hq.total,natDegree_add_le _ _ |>.trans (max_le_max hp.single hq.single)⟩

lemma sub (hp : Size p a b) (hq : Size q c d) :
    Size (p-q) (max a c) (max b d) :=
  ⟨hp.total.sub hq.total,natDegree_sub_le _ _ |>.trans (max_le_max hp.single hq.single)⟩

lemma neg (hp : Size p a b) : Size (-p) a b :=
  ⟨hp.total.neg,by rw [natDegree_neg];exact hp.single⟩

lemma mul (hp : Size p a b) (hq : Size q c d) :
    Size (p*q) (a+c) (b+d) :=
  ⟨hp.total.mul hq.total,natDegree_mul_le.trans (Nat.add_le_add hp.single hq.single)⟩

lemma pow (hp : Size p a b) (m : ℕ) : Size (p^m) (a*m) (b*m) :=
  ⟨hp.total.pow m,by rw [natDegree_pow,Nat.mul_comm m]; exact Nat.mul_le_mul_right m hp.single⟩

lemma one : Size 1 0 0 := ⟨Grade.one,by simp⟩
lemma numeral (n : ℕ) [n.AtLeastTwo] : Size (ofNat(n)) 0 0 :=
  ⟨Grade.numeral n, by change natDegree (n:ℝ[X][X]) ≤ 0; simp⟩
lemma scalar (k : ℝ) : Size (C (C k)) 0 0 := ⟨Grade.scalar _,by simp⟩
lemma first : Size (C Polynomial.X) 1 0 := ⟨Grade.X_left,by simp⟩
lemma second : Size Polynomial.X 1 1 := ⟨Grade.X_right,by simp⟩

end Size

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
