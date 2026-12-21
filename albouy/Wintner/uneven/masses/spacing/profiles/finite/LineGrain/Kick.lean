module

public import LineGrain.Force
public import LineGrain.Bound

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

def accel (K : Type) [Field K] (j : ℕ) : K := ((2*j*(j+1):ℕ):K)⁻¹ * 2

def jump (K : Type) [Field K] (n : ℕ) := accel K (2*n+1) - accel K (2*n)

lemma change_top {x f g : PS K} {k : ℤ} (a : Advance x f) (b : Budget k x)
    (c : Budget k (f-g)) (h : 0 < n) :
    Cap ((n:ℤ)-k) (coeff (n+1) x - pin (accel K n) * coeff n g) := by
  have u := (step_iff (liftBank K) (s:=coeff 0 x) (t:=coeff 1 x)).mpr ⟨⟨rfl,rfl⟩,a⟩
  have v := stepCap b c (coeff 0 x) (coeff 1 x) h
  rw [next_update _ h,map_sub] at v
  rw [←u,next_update _ h,accel,map_mul,map_ofNat]
  change Cap _ (pin (((2*n*(n+1):ℕ):K)⁻¹)*_ - _)
  convert v using 1
  simp only [liftBank,Bank.map,Bank.ground]
  ring

lemma top_response (d : Table I K) (h : 0<n) :
    Cap (2*(n:ℤ)-1) (coeff (2*n+3) (leading (universal d)) -
      pin (jump K n)*coeff (2*n) (impulse d)) := by
  have l := change_top (built d).dz.z (free d).zz (third d) (n:=2*n+1) (by omega)
  have r := change_top (built d).du.z (free d).uz (first d) (n:=2*n) (by omega)
  rw [coeff_succ_X_mul] at l
  rw [leading,map_sub,show 2*n+3=2*n+1+1+1 by omega,coeff_succ_X_mul,
    coeff_X_pow_mul _ 2 (2*n+1),jump,map_sub,sub_mul]
  rw [sub_sub_sub_comm]
  exact (l.raise (by omega)).sub (r.raise (by omega))

theorem top (d : Table I K) (i j : ℕ) (h : i+j+1=n) :
    ((screen d (2*n+3)).coeff i).coeff j =
    ((pin (jump K n) * ∑ l,pin (d.az l) * (pin (bin K n)*(strain (d.t l))^n)).coeff
       (i+1)).coeff j := by
  rw [highest _ _ _ _ (by omega)]
  have a := top_response d (n:=n) (by omega) (i+1) j (by omega)
  rw [Polynomial.coeff_sub,Polynomial.coeff_sub,sub_eq_zero,inverse_sum] at a
  exact a

end

end LineGrain
