module

public import LineCluster.Root

@[expose] public section
namespace LineCluster
noncomputable section
open scoped Matrix Classical
open Four LineCensus LineBalance Set Filter Topology
variable {m : Label→ℝ} {a b c d : ℝ}


variable {r : ℝ}

lemma Cut.test (e : Cut r) (x : 0<a) (y : 0<b) :
    0<margin a b ↔ b<r*a := by
  rw [formula x y,lt_div_iff₀ (show 0<a*(1+b/a)^2 by positivity),zero_mul]
  rw [← div_lt_iff₀ x]
  constructor
  · intro u
    by_contra! k
    rcases eq_or_lt_of_le k with j|j
    · rw [←j,e.zero] at u
      exact u.false
    exact ((falling e.1 j).trans_eq e.zero).not_ge u.le
  exact fun k=>e.zero ▸ falling (div_pos y x) k

/-- A sharp necessary condition for any positive central line. -/
theorem strict (e : Cut r) (p : ∀ i,0<m i) (x : 0<a) (y : 0<b) (z : 0<c)
    (g : Central m a b c) : b<r*max a c :=
  (e.test (lt_max_of_lt_left x) y).mp
    (required p x y z (le_max_left _ _) (le_max_right _ _) g)

/-- In this region the existence test for a turning plane is exact. -/
theorem criterion (e : Cut r) (p : ∀ i,0<m i) (x : 0<a) (y : 0<b) (z : 0<c)
    (w : r*max a c≤b) :
    OptionAt m a b c ↔ PairedOrder m ∧ a=c :=
  decide p x y z (le_max_left _ _) (le_max_right _ _)
    (le_of_not_gt (fun v=>w.not_gt ((e.test (lt_max_of_lt_left x) y).mp v)))

theorem simple (p : ∀ i,0<m i) (x : 0<a) (y : 0<b) (z : 0<c)
    (s : 3*a≤2*b) (t : 3*c≤2*b) :
    OptionAt m a b c ↔ PairedOrder m ∧ a=c := by
  obtain ⟨r,e,_,g⟩:=bracket
  apply criterion e p x y z
  rw [mul_max_of_nonneg _ _ e.1.le,max_le_iff]
  constructor <;> nlinarith

end

end LineCluster
