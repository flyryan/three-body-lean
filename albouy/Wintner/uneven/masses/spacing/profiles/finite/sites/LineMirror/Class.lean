module

public import LineMirror.Congruent

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open MvPolynomial
variable {d : ℕ} {x y : ℝ} {u v : ZMod d}

/-- A rational real represented using denominator one modulo d. -/
def Lift (d : ℕ) (x : ℝ) (u : ZMod d) :=
  ∃ a b : ℤ, (b:ℝ)≠0 ∧ x*b=a ∧ (a:ZMod d)=u ∧ (b:ZMod d)=1

lemma Lift.int (d : ℕ) (a : ℤ) : Lift d (a:ℝ) a :=
  ⟨a,1,by simp,by simp,rfl,by simp⟩

lemma Lift.add (p : Lift d x u) (q : Lift d y v) : Lift d (x+y) (u+v) := by
  obtain ⟨a,b,h,e,s,l⟩:=p
  obtain ⟨c,f,k,j,t,w⟩:=q
  refine ⟨a*f+c*b,b*f,?_,?_,?_,?_⟩
  · rw [Int.cast_mul];exact mul_ne_zero h k
  · push_cast
    rw [←e,←j]
    ring
  · simp [s,l,t,w]
  simp [l,w]

lemma Lift.mul (p : Lift d x u) (q : Lift d y v) : Lift d (x*y) (u*v) := by
  obtain ⟨a,b,h,e,s,l⟩:=p
  obtain ⟨c,f,k,j,t,w⟩:=q
  refine ⟨a*c,b*f,?_,?_,?_,?_⟩
  · rw [Int.cast_mul];exact mul_ne_zero h k
  · push_cast
    rw [←e,←j]
    ring
  · simp [s,t]
  simp [l,w]

lemma Lift.nz (p : Lift d x u) (n : u≠0) : x≠0 := by
  obtain ⟨a,_,_,e,rfl,_⟩:=p
  intro z
  rw [z,zero_mul] at e
  rw [Int.cast_eq_zero.mp e.symm,Int.cast_zero] at n
  exact n rfl

lemma Lift.pass (p : Lift d x u) (q : Lift d y v) (f : Eqn) :
    Lift d (aeval ![x,y] f) (aeval ![u,v] f) := by
  induction f using MvPolynomial.induction_on with
  | C z => simpa using Lift.int d z
  | add f g hf hg => rw [map_add,map_add];exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul,map_mul,aeval_X,aeval_X]
    apply hf.mul
    fin_cases i
    · exact p
    exact q

lemma Lift.rational (p : Lift d x u) : ∃ t : ℚ, (t:ℝ)=x := by
  obtain ⟨a,b,h,e,-⟩:=p
  refine ⟨a/b,?_⟩
  push_cast
  exact (div_eq_iff h).mpr e.symm

theorem class_test {q : Eqn} (r : Residual q) {n : ℕ}
    (h : (atNat q n n : ZMod d) ≠ 0)
    (p : Lift d x n) (s : Lift d y n) (b : 2<x) :
    Possible x (y+2) ↔ x=y := by
  have k : Lift d 2 2:=by simpa using Lift.int d 2
  rw [natural] at h
  rw [exact_at r b ((p.pass (s.add k) q).nz h),add_left_inj,eq_comm]

end

end LineMirror
