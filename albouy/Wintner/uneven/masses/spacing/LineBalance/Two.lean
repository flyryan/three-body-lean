module

public import LineBalance.Alternating

@[expose] public section
noncomputable section
namespace LineBalance
open Four LineCensus Set
open scoped Matrix Classical

variable {X m n : Label→ℝ} {κ ρ a b c t : ℝ}

def delta (m n : Label→ℝ) (κ ρ : ℝ) : Label→ℝ:=fun i=>ρ*m i-κ*n i

lemma scaled_gap (s : StrictMono X) (h : Steady m X κ) (k : Steady n X ρ) :
    delta m n κ ρ=0 ∨ Alternates (delta m n κ ρ) ∨ Alternates (delta n m ρ κ) := by
  have f (i : Label) : draw (delta m n κ ρ) X i =
      ρ*defect m X κ 0-κ*defect n X ρ 0 := by
    rw [←h i 0,←k i 0]
    have d : draw (delta m n κ ρ) X i=ρ*draw m X i-κ*draw n X i := by
      simp only [draw,delta,Finset.mul_sum,←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _=>by ring
    rw [d,defect,defect]
    ring
  have w:=alternating s f
  rwa [show -(delta m n κ ρ)=delta n m ρ κ by funext i; exact neg_sub _ _] at w

def EIndex (i : Label) := i=0 ∨ i=2
def OIndex (i : Label) := i=1 ∨ i=3

lemma Alternates.signs {i j : Label} (v : Alternates m) (a : EIndex i) (b : OIndex j) :
    m i<0 ∧ 0<m j := by
  constructor
  · rcases a with rfl|rfl
    exacts [v.1,v.2.2.1]
  rcases b with rfl|rfl
  exacts [v.2.1,v.2.2.2]

lemma no_cross {i j : Label} (p : ∀ i,0<m i)
    (a : EIndex i) (b : OIndex j) (r : m i=n i) (u : m j=n j) :
    ¬Alternates (delta m n κ ρ) := by
  intro f
  obtain ⟨k,l⟩:=f.signs a b
  unfold delta at k l
  rw [←r,sub_neg] at k
  rw [←u,sub_pos] at l
  exact (not_lt_of_ge ((mul_lt_mul_iff_left₀ (p j)).mp l).le)
    ((mul_lt_mul_iff_left₀ (p i)).mp k)

/-- For fixed ordered sites, two masses in positions of opposite parity
determine all the central masses, with no supplied multiplier or total mass. -/
theorem pin {i j : Label} (p : ∀ i,0<m i) (q : ∀ i,0<n i)
    (s : StrictMono X) (h : Steady m X κ) (k : Steady n X ρ)
    (a : EIndex i) (b : OIndex j) (r : m i=n i) (u : m j=n j) :
    κ=ρ ∧ m=n := by
  have f := (scaled_gap s h k).resolve_right (fun w=> w.elim
    (no_cross p a b r u) (no_cross q a b r.symm u.symm))
  have g (v : Label) : ρ*m v=κ*n v:=sub_eq_zero.mp (congrFun f v)
  have e:κ=ρ:=mul_right_cancel₀ (q i).ne' (by rw [←g i,r])
  subst ρ
  exact ⟨rfl,funext fun l=>mul_left_cancel₀ (h.positive p s.injective).ne' (g l)⟩

end LineBalance
