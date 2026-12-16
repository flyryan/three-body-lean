module

public import ThreeBody.SpatialAllRowsEncoding

/-! # The decoupled radial input to the contact recurrence -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
namespace ContactSeries.Lift
namespace RadialLimit
open Program
variable {n k : ℕ}

/-- A limit of physical rows. We use the polynomial recurrence at this point,
without asserting physical realizability at a zero mass scale. -/
def limit : Data := ⟨0,1,0,0,0,1,-1,0,0,0,0⟩
def raw := input limit
def layers : Table ℝ := fun n => book raw n n
def a (n : ℕ) := (layers n).a
def d (n : ℕ) := (layers n).d
def h (n : ℕ) := (layers n).h
def p (n : ℕ) := (layers n).p
def core (n : ℕ) := (layers n).core
def tilt (n : ℕ) := (layers n).tilt

lemma zero : a 0=1 ∧ d 0=0 ∧ h 0=0 ∧ p 0=1 ∧ core 0=0 ∧ tilt 0=0 := by
  unfold a d h p core tilt layers
  rw [Program.start]
  norm_num [seed,Engine.num]

lemma lookup (hk : k≤n) : book raw n k=layers k := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [past raw hn,ih]

lemma get (n : ℕ) : record limit (n+4)=a n := by
  change (0:ℝ)*(book raw (n+4) (n+4)).c+1*lag (book raw (n+4)) (n+4) 4 Layer.a=_
  rw [zero_mul,zero_add,one_mul,lag,ite_eq_left (by omega),Nat.add_sub_cancel,
    lookup (by omega)]
  rfl

lemma now (hn : 0<n) : layers n=step raw (book raw (n-1)) n := by
  cases n with
  | zero => omega
  | succ n => exact present raw n

lemma middle_eq (f g : Layer ℝ → ℝ) (n : ℕ) :
    middle (book raw (n-1)) n f g=mid (fun i => f (layers i)) (fun i => g (layers i)) n := by
  rw [middle_real,mid,mid]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [lookup (show i+1≤n-1 by omega),lookup (by omega)]

lemma adjust_eq (n : ℕ) :
    adjust (book raw (n-1)) n Layer.a Layer.p=correction a p n := by
  rw [adjust_real,correction,correction]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [lookup (show i+1≤n-1 by omega),lookup (by omega)]
  rfl

end RadialLimit
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
