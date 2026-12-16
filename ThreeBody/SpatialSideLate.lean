module

public import ThreeBody.SpatialSideReadout

/-! # Deciding when the signed entry first affects a reading -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

variable {p q : Shape} {x y : Row}

theorem level_zero :
    EqualLengths 0 p ↔ equal (key p).length :=
  ⟨fun h => ⟨h.ab.value,h.bc.value⟩,fun h => ⟨.zero h.1,.zero h.2⟩⟩

theorem level_one (P : Dynamics T i j k p) :
    EqualLengths 1 p ↔ equal (key p).length ∧ equal (key p).slope := by
  have ha := first_pair P.first P.second
  have hb := first_pair P.second P.third
  constructor
  · intro h
    obtain ⟨a,b⟩ := ha.mp h.ab
    obtain ⟨c,d⟩ := hb.mp h.bc
    exact ⟨⟨a,c⟩,b,d⟩
  rintro ⟨⟨a,c⟩,b,d⟩
  exact ⟨ha.mpr ⟨a,b⟩,hb.mpr ⟨c,d⟩⟩

theorem level_two (P : Dynamics T i j k p) :
    EqualLengths 2 p ↔ equal (key p).length ∧ equal (key p).slope ∧ equal (key p).speed := by
  rw [second_inside P,EqualRows,close_iff,close_iff]
  simp only [key,equal,snapshot,Prod.mk.injEq]
  tauto

def CorrectAt (p q : Shape) : Option ℕ → Prop
  | none => Three 5 p q
  | some r => r ≤ 5 ∧ ¬ Three r p q ∧ ∀ k < r, Three k p q

lemma first_difference (hn : n+1 ≤ 5) (hp : Three n p q) (hf : ¬ Three (n+1) p q) :
    CorrectAt p q (some (n+1)) :=
  ⟨hn,hf,fun _ h => hp.lower (Nat.le_of_lt_succ h)⟩

theorem later_difference (P : Dynamics T i j k p) (Q : Dynamics T i j k q)
    (h : Rows 0 p q) (hd : p.d 0 ≠ q.d 0) :
    CorrectAt p q (if ¬equal (key p).length then some 3
      else if ¬equal (key p).slope then some 4
      else if ¬equal (key p).speed then some 5 else none) := by
  have he (n : ℕ) : Three (n+3) p q ↔ EqualLengths n p := by
    rw [compare_orders P Q,and_iff_right h,or_iff_right hd]
  split
  · rename_i ha
    exact first_difference (n:=2) (by decide) (extend P Q h) (fun u => ha (level_zero.mp ((he 0).mp u)))
  rename_i ha
  have hx := not_not.mp ha
  have hs := (he 0).mpr (level_zero.mpr hx)
  split
  · rename_i hb
    exact first_difference (n:=3) (by decide) hs (fun u => hb ((level_one P).mp ((he 1).mp u)).2)
  rename_i hb
  have hy := not_not.mp hb
  have hl := (he 1).mpr ((level_one P).mpr ⟨hx,hy⟩)
  split
  · rename_i hc
    exact first_difference (n:=4) (by decide) hl (fun u => hc ((level_two P).mp ((he 2).mp u)).2.2)
  rename_i hc
  exact (he 2).mpr ((level_two P).mpr ⟨hx,hy,not_not.mp hc⟩)

end ThreeBody.Space.Sides
