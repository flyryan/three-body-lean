module

public import LineGrain.Diagonal

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

def evenMoment (d : Table I K) (i : ℕ) := ∑ l,d.az l * ((d.t l)^2)^i

def multiplier (K : Type) [Field K] (n i : ℕ) := jump K n * bin K n * (n.choose i : K)

theorem corner (d : Table I K) (i j n : ℕ) (h : i+j+1=n) :
    ((screen d (2*n+3)).coeff i).coeff j =
      multiplier K n (i+1) * evenMoment d (i+1) := by
  rw [top _ _ _ h,mul_sum,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff,
    evenMoment,mul_sum]
  refine sum_congr rfl fun l _=>?_
  rw [←mul_assoc,←mul_assoc,←map_mul,←map_mul,scalar_cell _ _ _ _ _ (by omega)]
  unfold multiplier
  ring

variable {p : LineScale.Params K}

theorem lower (h : Data p d) (j : ℕ) :
    ((screen d (5+2*j)).coeff 0).coeff j=0 := by
  rw [show 5+2*j=2*(j+1)+3 by omega,corner _ _ _ _ (by omega)]
  have t : evenMoment d 1=0 := by
    simp only [evenMoment,pow_one,sq]
    exact h.ztt
  rw [t,mul_zero]

theorem slope (d : Table I K) (j : ℕ) :
    ((screen d (7+2*j)).coeff 1).coeff j=multiplier K (j+2) 2 * evenMoment d 2 := by
  rw [show 7+2*j=2*(j+2)+3 by omega,corner _ _ _ _ (by omega)]

end

end LineGrain
