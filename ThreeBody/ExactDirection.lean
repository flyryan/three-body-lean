module

public import ThreeBody.MiddleDirection
public import ThreeBody.RefinedLaunch

/-! # The polynomial turning test, over exact rational inputs -/
@[expose] public section
namespace ThreeBody.Exact
variable {n : ℕ}

def direction (Q V : Triple n) :=
  dot (r Q) (l Q)*dot (r V) (r Q) - y Q*dot (r V) (l Q)

def spread (a b c : ℚ) := 2*((a-b)^2+(b-c)^2+(c-a)^2)
def sideValue (m n a b c : ℚ) := 3*(m+n)*(a-c)+(m-n)*(3*b-(a+b+c))
def forced (m n a b c : ℚ) :=
  decide (0 < sideValue m n a b c ∧ (m-n)^2*spread a b c < sideValue m n a b c^2)

theorem direction_cast (Q V : Triple n) :
    (direction Q V:ℝ) = Axis.direction (embed Q) (embed V) := by
  unfold direction
  push_cast
  rw [y_cast,dot_cast,dot_cast,dot_cast,l,r,r,sub_cast,sub_cast,sub_cast]
  unfold Axis.direction Axis.turn Axis.x rightGap Uniform.d23 embed
  rw [← neg_sub (point Q.2.1) (point Q.1),inner_neg_right,inner_neg_right]
  ring

theorem forced_iff (m n a b c : ℚ) :
    forced m n a b c = true ↔ Axis.ForcesTurn m n a b c := by
  rw [forced,decide_eq_true_eq,Axis.ForcesTurn,Axis.spread,Axis.test,sideValue,spread]
  norm_cast

namespace Parameters
variable (p : Parameters) {Q V : Triple n}

def rejectsSide (Q V : Triple n) :=
  forced p.b p.c (x Q) (y Q) (z Q) && decide (0 ≤ direction Q V)

theorem side_exclusion (hr : p.rejectsSide Q V = true) : ¬p.Direct Q V := by
  rw [rejectsSide,Bool.and_eq_true,decide_eq_true_eq,forced_iff,x_cast,y_cast,z_cast] at hr
  rintro ⟨t,H⟩
  have hd := H.side_test hr.1
  rw [← direction_cast] at hd
  exact hr.2.not_gt (by exact_mod_cast hd)

def next (p : Parameters) : Parameters := ⟨p.b,p.c,p.a,p.g,p.hb,p.hc,p.ha,p.hg⟩
def reverse (p : Parameters) : Parameters := ⟨p.a,p.c,p.b,p.g,p.ha,p.hc,p.hb,p.hg⟩

lemma rotate_direct (h : p.Direct Q V) :
    p.next.Direct (Relabel.cycle Q) (Relabel.cycle V) := by
  obtain ⟨t,H⟩ := h
  exact ⟨t,Relabel.cycle_direct H⟩

lemma reverse_direct (h : p.Direct Q V) :
    p.reverse.Direct (Relabel.flip Q) (Relabel.flip V) := by
  obtain ⟨t,H⟩ := h
  exact ⟨t,Relabel.flip_direct H⟩

def rejectsPair (Q V : Triple n) :=
  p.rejectsSide Q V || p.reverse.rejectsSide (Relabel.flip Q) (Relabel.flip V)

theorem pair_exclusion (hr : p.rejectsPair Q V = true) : ¬p.Direct Q V := by
  rw [rejectsPair,Bool.or_eq_true] at hr
  rcases hr with h|h
  · exact p.side_exclusion h
  exact fun hh => p.reverse.side_exclusion h (p.reverse_direct hh)

def rejectsTurn (Q V : Triple n) :=
  p.rejectsPair Q V || p.next.rejectsPair (Relabel.cycle Q) (Relabel.cycle V) ||
    p.next.next.rejectsPair (Relabel.cycle (Relabel.cycle Q)) (Relabel.cycle (Relabel.cycle V))

theorem turn_exclusion (hr : p.rejectsTurn Q V = true) : ¬p.Direct Q V := by
  simp only [rejectsTurn,Bool.or_eq_true] at hr
  rcases hr with (h|h)|h
  · exact p.pair_exclusion h
  · exact fun hh => p.next.pair_exclusion h (p.rotate_direct hh)
  exact fun hh => p.next.next.pair_exclusion h (p.next.rotate_direct (p.rotate_direct hh))

end Parameters
end ThreeBody.Exact
