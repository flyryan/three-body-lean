module

public import LineDigits.Flow

@[expose] public section
namespace LineScale
noncomputable section
open LineDigits Finset
variable {R : Type} [Field R] [CharZero R]


/-- Weight used by the column sequences. The index zero case is unscaled. -/
def factor (i : ℕ) := 4^(i-1) * i.factorial * (i-1).factorial

lemma factor_zero : factor 0 = 1 := rfl
lemma factor_one : factor 1 = 1 := rfl

lemma pos (i : ℕ) : 0 < factor i :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

lemma step_factor {i : ℕ} (h : 0<i) : factor (i+1) = 4 * i * (i+1) * factor i := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Nat.succ_eq_add_one]
  simp only [factor,Nat.add_sub_cancel,Nat.factorial_succ,pow_succ]
  ring1

lemma pairs_factor {i j : ℕ} (h : 0<j) (g : j<i) :
    4*i*pairs i j * factor j * factor (i-j)=factor i := by
  have a:=Nat.choose_mul_factorial_mul_factorial (show j-1≤i-1 from by omega)
  have b:=Nat.choose_mul_factorial_mul_factorial (show i-j-1≤i-1 from by omega)
  rw [show i-1-(j-1)=i-j by omega] at a
  rw [show i-1-(i-j-1)=j by omega] at b
  have c : 4*4^(j-1)*4^(i-j-1)=(4:ℕ)^(i-1) := by
    rw [mul_assoc,←pow_add,←pow_succ',show j-1+(i-j-1)+1=i-1 by omega]
  have d : i.factorial=i*(i-1).factorial := by
    have f:=Nat.factorial_succ (i-1)
    rwa [Nat.sub_add_cancel (show 1≤i by omega)] at f
  unfold pairs factor
  calc
    _ = 4*4^(j-1)*4^(i-j-1)*i *
         ((i-1).choose (j-1)*(j-1).factorial*(i-j).factorial) *
         ((i-1).choose (i-j-1)*(i-j-1).factorial*j.factorial) := by ring
    _ = _ := by rw [a,b,c,d];ring

def gain (R : Type) [Field R] (i : ℕ) : R := (factor i:R)
def full (R : Type) [Field R] (i : ℕ) : R := if i=0 then 1 else 4*gain R i

lemma gain_ne (i : ℕ) : gain R i ≠ 0 := Nat.cast_ne_zero.mpr (pos i).ne'

omit [CharZero R] in
lemma gain_prod {i j : ℕ} (h : 0<j) (g : j<i) :
    (4:R)*i*(pairs i j)*gain R j*gain R (i-j)=gain R i := by
  unfold gain
  simpa using congrArg (fun x : ℕ=>(x:R)) (pairs_factor h g)

omit [CharZero R] in
lemma gain_step {i : ℕ} (h : 0<i) :
    gain R (i+1)=4*(i:R)*(i+1)*gain R i := by
  unfold gain
  simpa using congrArg (fun x : ℕ=>(x:R)) (step_factor h)

end

end LineScale
