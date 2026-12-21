module

public import LineGrain.Axis

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

def impulse (d : Table I K) :=
  scan (push pin d).az (fun i=>radialPart (d.t i))

omit [CharZero K] in
lemma aggregate (a : I → K) {f z : I → PS K} {k : ℤ}
    (h : ∀ i,Budget k (f i-z i)) :
    Budget k (scan (fun i=>pin (a i)) f-scan (fun i=>pin (a i)) z) := by
  rw [scan,scan,←sum_sub_distrib]
  apply Budget.sum
  intro i _
  rw [←mul_sub]
  exact Budget.pin_mul _ (h i)

def U (d : Table I K) :=
  scan (push pin d).az (load (push pin d) (universal d) (universal d).u)

def Z (d : Table I K) :=
  scan (push pin d).az (load (push pin d) (universal d) (universal d).z)

lemma first (d : Table I K) : Budget 1 (U d-impulse d) :=
  aggregate d.az (edge_u d)

lemma third (d : Table I K) : Budget 2 (Z d-X*impulse d) := by
  rw [impulse,←scan_left]
  exact aggregate d.az (edge_z d)

lemma inverse_sum (d : Table I K) (n : ℕ) : coeff (2*n) (impulse d)=
    ∑ i,pin (d.az i)* (pin (bin K n)*(strain (d.t i))^n) := by
  simp only [impulse,scanned,takeWith,push,radial_coeff]

end

end LineGrain
