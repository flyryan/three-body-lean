module

public import ThreeBody.SpaceRarityMembers
public import ThreeBody.SpaceRarityJets

/-! # Simultaneous interval control of values and two derivatives -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

structure Covers (u : Row Hull) (v : Row ℝ) : Prop where
  val : u.val.holds v.val
  speed : u.speed.holds v.speed
  change : u.change.holds v.change

namespace Covers

variable {A B : Row Hull} {a b : Row ℝ}

lemma plus (h : Covers A a) (g : Covers B b) : Covers (A.add B) (a.add b) :=
  ⟨plus_ok h.val g.val,plus_ok h.speed g.speed,plus_ok h.change g.change⟩

lemma sub (h : Covers A a) (g : Covers B b) : Covers (A.sub B) (a.sub b) :=
  ⟨sub_ok h.val g.val,sub_ok h.speed g.speed,sub_ok h.change g.change⟩

lemma neg (h : Covers A a) : Covers A.neg a.neg :=
  ⟨neg_ok h.val,neg_ok h.speed,neg_ok h.change⟩

lemma mul (h : Covers A a) (g : Covers B b) :
    Covers (A.mul (point 2) B) (a.mul ((2:ℕ):ℝ) b) :=
  ⟨times_ok h.val g.val,plus_ok (times_ok h.val g.speed) (times_ok h.speed g.val),
    plus_ok (plus_ok (times_ok h.val g.change)
      (times_ok (times_ok (nat 2) h.speed) g.speed)) (times_ok h.change g.val)⟩

lemma run {T D : Row Hull} {t d : Row ℝ}
    (ha : Covers A a) (hb : Covers B b) (ht : Covers T t) (hd : Covers D d)
    (e : Arc.Expr) : Covers (Arc.Expr.run point A B T D e)
      (Arc.Expr.run (fun i => (i:ℝ)) a b t d e) := by
  induction e with
  | mean => exact ha
  | share => exact hb
  | time => exact ht
  | angle => exact hd
  | num i => exact ⟨nat i,nat 0,nat 0⟩
  | neg x h => exact h.neg
  | add x y h g => exact h.plus g
  | sub x y h g => exact h.sub g
  | mul x y h g => exact h.mul g

end Covers
end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
