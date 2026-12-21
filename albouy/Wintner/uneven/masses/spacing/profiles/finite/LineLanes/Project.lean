module

public import LineLanes.Kernel

@[expose] public section
namespace LineLanes
open Data
variable {K : Type} [Field K]


lemma value_sub {j : ℕ} {r : Equation} (x y : ℕ → K) (c : K) :
    value (fun i=>x i-c*y i) j r = value x j r - c*value y j r := by
  induction r with
  | nil=>simp [value]
  | cons a r ih=>
    obtain ⟨i,t⟩:=a
    rw [value,value,value,ih,zsmul_eq_mul,zsmul_eq_mul,zsmul_eq_mul]
    ring1

lemma solves.sub {x y : ℕ → K} {s : List Bundle} (h : solves x s) (g : solves y s) (c : K) :
    solves (fun i=>x i-c*y i) s := by
  intro p m j k
  rw [value_sub,h p m j k,g p m j k,mul_zero,sub_zero]

def restrict (x : ℕ → K) (i : ℕ) : K := if legal i then x i else 0

lemma value_restrict {j : ℕ} {r : Equation} (x : ℕ → K)
    (h : ∀ a∈r, Fits a.1 j) : value (restrict x) j r = value x j r := by
  induction r with
  | nil=>rfl
  | cons a r ih=>
    obtain ⟨i,t⟩:=a
    have m : legal (i+j) := (h (i,t) (List.mem_cons_self ..)).bound
    rw [value,value,ih (fun a l=>h a (List.mem_cons_of_mem _ l))]
    simp only [restrict,m,ite_true]

lemma solves.restrict {x : ℕ → K} (h : solves x laws) : solves (restrict x) laws := by
  intro p m j k
  rw [value_restrict x (fits_of_mem m k),h p m j k]

lemma pins_of {x : ℕ → K} (h : solves x laws)
    (a : x 0=0) (b : x 1458=0) (c : x 1459=0) : solves x bundles := by
  intro p m j k
  rcases List.mem_append.mp m with w | w
  · exact h p w j k
  simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl | rfl | rfl <;>
    simp only [pin0Shifts,pin1Shifts,pin2Shifts,List.mem_singleton] at k <;>
    subst j <;> simp [pin0,pin1,pin2,value,a,b,c]

lemma zeroes [CharZero K] {x : ℕ → K} (h : solves x laws)
    (a : x 0=0) (b : x 1458=0) (c : x 1459=0) {j : ℕ} (hj : legal j) : x j=0 := by
  have d : solves (restrict x) bundles:=pins_of h.restrict
    (by simp [restrict,a]) (by simp [restrict,b]) (by simp [restrict,c])
  have m := vanishes d (fun j n=>ite_eq_right fun l=>n (mem_keys l)) j
  simpa only [restrict,hj,ite_true] using m

end LineLanes
