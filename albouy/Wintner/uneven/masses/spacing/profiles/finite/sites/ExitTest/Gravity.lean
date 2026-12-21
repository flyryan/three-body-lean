module

public import ExitTest.Track
public import Tilt.Vector
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section
namespace ExitTest

open Tilt MvPolynomial

/-- Variables valid for an arbitrary finite number of bodies. U=q/t,
Y=q−tu, W=t(v−u) and R is the array of reciprocal distances in U. -/
inductive Name (ι : Type)
  | time
  | mass (i : ι)
  | U (i : ι) (k : Idx)
  | Y (i : ι) (k : Idx)
  | W (i : ι) (k : Idx)
  | R (i j : ι)
deriving Fintype

open Name
variable {ι : Type}
abbrev Algebraic (ι : Type) := Poly (Name ι)
def invTime (ι : Type) : Algebraic ι := X time

def gap (i : ι) (k : Idx) : Algebraic ι :=
  X (W i k) - X (Y i k)

def drop (i j : ι) : Algebraic ι :=
  ∑ k, (X (U j k) - X (U i k)) * (gap j k - gap i k)

variable [Fintype ι]

def pull (i : ι) (k : Idx) : Algebraic ι :=
  ∑ j, (X (mass j) * (X (R i j))^3) * (X (U j k)-X (U i k))

def rule : Name ι → Algebraic ι
  | time => -invTime ι
  | mass _ => 0
  | U i k => invTime ι * gap i k
  | Y i k => X (W i k)
  | W i k => X (W i k)+pull i k
  | R i j => invTime ι * (-(X (R i j))^3 * drop i j)

abbrev action (ι : Type) [Fintype ι] := flow (rule (ι:=ι))

lemma on_X (i : Name ι) : action ι (X i)=rule i := mkDerivation_X ℚ _ _
lemma time_rule : action ι (invTime ι) = -invTime ι := on_X time

lemma drift_dvd (i : ι) (k : Idx) : invTime ι ∣ action ι (pull i k) := by
  unfold pull
  rw [map_sum]
  refine Finset.dvd_sum fun j _ => ?_
  simp only [Derivation.leibniz,Derivation.leibniz_pow,map_sub,smul_eq_mul,
    nsmul_eq_mul,on_X,rule]
  refine ⟨X (mass j) * (X (R i j)^3 * (gap j k-gap i k) -
    3 * X (R i j)^5 * (X (U j k)-X (U i k)) * drop i j),?_⟩
  ring

lemma certifiable (i : Name ι) : Ready (action ι) (invTime ι) (X i) := by
  have h (j : ι) (k : Idx) : Ready (action ι) (invTime ι) (X (W j k)) := by
    apply take 1
    rw [step,on_X,rule,Nat.cast_one,one_mul,add_sub_cancel_left]
    apply take 0
    rw [step,Nat.cast_zero,zero_mul,sub_zero]
    exact ready_dvd (drift_dvd _ _)
  cases i with
  | W i k => exact h i k
  | _ =>
    apply take 0
    rw [step,Nat.cast_zero,zero_mul,sub_zero,on_X,rule]
    first | exact h _ _ | exact ready_dvd (by simp [invTime])

theorem stops (p : Algebraic ι) : Nonempty (Route (action ι) (invTime ι) p) :=
  closes time_rule certifiable _

end ExitTest
