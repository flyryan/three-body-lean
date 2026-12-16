module

public import ThreeBody.SpaceRarityJoinMode

/-! # Homogeneous values under a ring map -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Rarity.Arc

theorem mapped {R S : Type} [Ring R] [Ring S] (φ : R →+* S) :
    Tracks (ordinary R) (ordinary S) (fun x y => φ x = y) := by
  refine ⟨map_natCast φ,?_,?_,?_,?_⟩
  · rintro x _ rfl
    exact map_neg φ x
  · rintro x _ z _ rfl rfl
    exact map_add φ x z
  · rintro x _ z _ rfl rfl
    exact map_sub φ x z
  rintro x _ z _ rfl rfl
  exact map_mul φ x z

lemma extend_real (h x : ℝ) (j k : ℕ) :
    (ordinary ℝ).extend h (x*h^j) (k-j)=x*h^max j k := by
  have ht (n : ℕ) : (ordinary ℝ).extend h (x*h^j) n=x*h^(j+n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Mode.extend,ih]
      change h*(x*h^(j+n))=x*h^(j+(n+1))
      rw [← Nat.add_assoc,pow_succ]
      ring
  rw [ht,show j+(k-j)=max j k by omega]

theorem real_form (r w t d h : ℝ) (e : Expr) :
    (ordinary ℝ).form r (w*h) (t*h) (d*h) h e=e.scalar r w t d*h^grade e := by
  induction e with
  | mean => simp [Mode.form,Expr.scalar,grade]
  | share => simp [Mode.form,Expr.scalar,grade]
  | time => simp [Mode.form,Expr.scalar,grade]
  | angle => simp [Mode.form,Expr.scalar,grade]
  | num i => simp [Mode.form,Expr.scalar,grade,ordinary]
  | add f g i j =>
    rw [Mode.form,i,j,extend_real,extend_real,max_comm (grade g),Expr.scalar,grade,add_mul]
    rfl
  | sub f g i j =>
    rw [Mode.form,i,j,extend_real,extend_real,max_comm (grade g),Expr.scalar,grade,sub_mul]
    rfl
  | neg f i =>
    rw [Mode.form,i,Expr.scalar,grade,neg_mul]
    rfl
  | mul f g i j =>
    rw [Mode.form,i,j,Expr.scalar,grade,pow_add]
    exact mul_mul_mul_comm _ _ _ _

end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
