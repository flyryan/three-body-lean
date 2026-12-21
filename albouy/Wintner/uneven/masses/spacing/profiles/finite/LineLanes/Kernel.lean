module

public import LineLanes.NullShift

@[expose] public section
namespace LineLanes
open Data
variable {K : Type} [Field K]


/-- Only unshifted input is required from the recurrence. -/
def satisfies (x : ℕ → K) := ∀ p∈laws, value x 0 p.1=0

lemma value_relation {j : ℕ} {x u v : ℕ → K} {c d : K} {r : Equation}
    (h : ∀ a∈r, x (a.1+j)=c*u a.1 + d*v a.1) :
    value x j r=c*value u 0 r + d*value v 0 r := by
  induction r with
  | nil=>simp [value]
  | cons a r ih=>
    obtain ⟨i,t⟩:=a
    specialize ih fun a m=>h a (List.mem_cons_of_mem _ m)
    simp only [value,ih,h (i,t) (List.mem_cons_self ..),Nat.add_zero,zsmul_eq_mul]
    ring1

lemma value_int {x : ℕ → ℤ} {r : Equation} :
    value (fun i=>(x i : K)) 0 r = (testNull x 0 r : K) := by
  induction r with
  | nil=>simp [value,testNull]
  | cons a r ih=>
    obtain ⟨i,t⟩:=a
    rw [value,testNull,ih,zsmul_eq_mul,Int.cast_add,Int.cast_mul]

lemma null_intro {x : ℕ → ℤ} (h : validNull x) : satisfies (fun i=>(x i : K)) := by
  intro p m
  have w : testNull x 0 p.1 = 0 := eq_of_beq (List.all_eq_true.mp h p m)
  rw [value_int,w,Int.cast_zero]

lemma lift_rows {x u v : ℕ → K} (b : satisfies u) (c : satisfies v)
    (h : ∀ j, ∃ r s : K, ∀ i, Fits i j → x (i+j)=r*u i+s*v i) : solves x laws := by
  intro p m j k
  obtain ⟨r,s,z⟩:=h j
  rw [value_relation (x:=x) (u:=u) (v:=v) (c:=r) (d:=s) (r:=p.1) (j:=j)
    (fun a w=>z a.1 (fits_of_mem m k a w)),b p m,c p m,mul_zero,mul_zero,zero_add]

lemma lift_simple {x : ℕ → K} (b : satisfies x)
    (h : ∀ j, ∃ r : K, ∀ i, Fits i j → x (i+j)=r*x i) : solves x laws := by
  refine lift_rows b b fun j=>?_
  obtain ⟨r,g⟩:=h j
  exact ⟨r,0,fun i m=>by rw [g i m,zero_mul,add_zero]⟩

lemma null_phi : solves (fun i=>(phi i : K)) laws :=
  lift_simple (null_intro one) fun j=>⟨uFactor j,fun i f=>by rw [f.u,Int.cast_mul]⟩

lemma null_psi : solves (fun i=>(psi i : K)) laws :=
  lift_simple (null_intro two) fun j=>⟨vFactor j,fun i f=>by rw [f.v,Int.cast_mul]⟩

lemma null_chi : solves (fun i=>(chi i : K)) laws :=
  lift_rows (null_intro three) (null_intro two)
    fun j=>⟨vFactor j,tFactor j,fun i f=>by rw [f.t,Int.cast_add,Int.cast_mul,Int.cast_mul]⟩

end LineLanes
