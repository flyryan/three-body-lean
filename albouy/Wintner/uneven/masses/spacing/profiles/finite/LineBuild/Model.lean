module

public import LineBuild.Operator

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]
variable {I : Type} [Fintype I] {d : Table I A} {y z : Flight I A} {r w : A} {n : ℕ} {b : Bank A}

omit [Fintype I] in
lemma start_radius (e : Start y 1) (d : Table I A) (r w : A) (i : I) :
    coeff 0 (rad d y r w i)=1 := by
  have l : coeff 0 (lane d y.u i)=1 := by
    rw [lane,map_add,map_add,coeff_C_mul,coeff_C_mul,e.ux.1,e.uy.1,e.uz.1]
    ring1
  have m : coeff 0 (lane d y.m i)=0 := by
    rw [lane,map_add,map_add,coeff_C_mul,coeff_C_mul,e.mx.1,e.my.1,e.mz.1]
    ring1
  have u : coeff 0 (lane d y.z i)=0 := by
    rw [lane,map_add,map_add,coeff_C_mul,coeff_C_mul,e.zx.1,e.zy.1,e.zz.1]
    ring1
  rw [coeff_zero_eq_constantCoeff_apply] at l m u
  simp only [rad,coeff_zero_eq_constantCoeff_apply,map_add,map_mul,map_pow,l,m,u]
  ring1

lemma mechanics (h : step b d r w y=y) : Base d y r w := by
  obtain ⟨s,u,m,z,f⟩:=stationary h
  refine ⟨s,?_,u,m,z⟩
  intro i
  apply cubic b (start_radius s d r w i) (s.f i)
  rw [f]
  exact inverse_eq b (start_radius s d r w i)

def emptyFlight (I A : Type) [CommRing A] : Flight I A :=
  ⟨rest _,rest _,rest _,fun _=>0⟩

def solution (b : Bank A) (d : Table I A) (r w : A) : Flight I A :=
  diagonal fun n=>(step b d r w)^[n] (emptyFlight I A)

theorem solved (b : Bank A) (d : Table I A) (r w : A) :
    Base d (solution b d r w) r w :=
  mechanics ((contract b d r w).equilibrium _)

variable {K : Type} [Field K] [CharZero K]

def liftBank (K : Type) [Field K] [CharZero K] : Bank (Biv K) :=
  (Bank.ground K).map pin

def universal (d : Table I K) :=
  solution (liftBank K) (push pin d) (width K) (height K)

theorem built (d : Table I K) : Model d (universal d) :=
  solved _ _ _ _

#print axioms built

end

end LineBuild
