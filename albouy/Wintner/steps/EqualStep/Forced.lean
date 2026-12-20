module

public import EqualStep.LevelEqual
public import EqualStep.InclinedEnd
public import EqualStep.Vertical

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

/-- The only possible profile of the limiting intercept has both nonlinear
coordinates equal. The argument needs just the nonzero signed scale. -/
theorem forced (h : 0<r) (e : a≠0) (k : Sector δ t)
    (d : Script r a β δ t p w J P L N) :
    r=1 ∧ δ=1 ∧ t=1 := by
  rcases k with k|⟨k,k'⟩
  · subst δ
    suffices r=1 ∧ t=1 from ⟨this.1,rfl,this.2⟩
    by_contra y
    rcases choose d e h y with ⟨f,l,g⟩|⟨x,q⟩
    · subst β
      obtain ⟨_,_,i,j⟩:=Level.change e l g d
      by_cases m : r=1
      · subst r
        obtain ⟨a,b,_⟩:=Level.consequence j i l
        exact y ⟨rfl,Level.Equal.only a b⟩
      exact Level.impossible j i l h m
    exact Inclined.no_half_shear e h y q d x
  subst δ t
  exact (Vertical.excluded d e h).elim

end EqualStep.Pack
