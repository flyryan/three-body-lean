module

public import LineBuild.Advance

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]
variable {I : Type} [Fintype I] {d : Table I A} {y z : Flight I A} {r w : A} {n : ℕ} {b : Bank A}

def rest (A : Type) [CommRing A] : Triple A := ⟨0,0,0⟩
def axis (A : Type) [CommRing A] : Triple A := ⟨1,0,0⟩
def side (A : Type) [CommRing A] : Triple A := ⟨0,1,0⟩

def advanceBody (b : Bank A) (d : Table I A) (y : Flight I A) : Flight I A :=
  ⟨advance b d y (axis A) (rest A) y.u, advance b d y (rest A) (side A) y.m,
    advance b d y (rest A) (axis A) y.z, y.f⟩

/-- Use the new columns to evaluate the inverse powers. The degree-n
outputs then need input coefficients only up to n−1. -/
def step (b : Bank A) (d : Table I A) (r w : A) (y : Flight I A) : Flight I A :=
  {advanceBody b d y with f := fun i=>inverse b (rad d (advanceBody b d y) r w i)}

lemma step_factor (b : Bank A) (d : Table I A) (r w : A) (y : Flight I A) (i : I) :
    (step b d r w y).f i=inverse b (rad d (step b d r w y) r w i) := rfl

lemma step_same
    (u : Together n (step b d r w y).u (step b d r w z).u)
    (m : Together n (step b d r w y).m (step b d r w z).m)
    (l : Together n (step b d r w y).z (step b d r w z).z) :
    Same n (step b d r w y) (step b d r w z) :=
  ⟨u,m,l,fun i=>common_inverse b
    (same_radius (y:=step b d r w y) (z:=step b d r w z) u m l d r w i)⟩

lemma contract (b : Bank A) (d : Table I A) (r w : A) : Contract (step b d r w) := by
  constructor
  · intro x y
    apply step_same
    · exact (origins b d x (axis A) (rest A) x.u).pair
        (origins b d y (axis A) (rest A) y.u)
    · exact (origins b d x (rest A) (side A) x.m).pair
        (origins b d y (rest A) (side A) y.m)
    · exact (origins b d x (rest A) (axis A) x.z).pair
        (origins b d y (rest A) (axis A) y.z)
  · intro n x y e
    exact step_same (updating b d _ _ e e.u)
      (updating b d _ _ e e.m) (updating b d _ _ e e.z)

lemma stationary {y : Flight I A} (h : step b d r w y=y) :
    Start y 1 ∧ Drive d y.u (load d y y.u) ∧ Drive d y.m (load d y y.m) ∧
    Drive d y.z (load d y y.z) ∧ ∀ i,y.f i=inverse b (rad d y r w i) := by
  have hu : advance b d y (axis A) (rest A) y.u=y.u:=congrArg Flight.u h
  have hm : advance b d y (rest A) (side A) y.m=y.m:=congrArg Flight.m h
  have hz : advance b d y (rest A) (axis A) y.z=y.z:=congrArg Flight.z h
  obtain ⟨⟨ua,ub,uc⟩,e⟩:=(advance_iff b y).mp hu
  obtain ⟨⟨ma,mb,mc⟩,f⟩:=(advance_iff b y).mp hm
  obtain ⟨⟨za,zb,zc⟩,g⟩:=(advance_iff b y).mp hz
  have l (i : I) : y.f i=inverse b (rad d y r w i) := by
    have o:=step_factor b d r w y i
    rw [h] at o
    exact o
  refine ⟨⟨ua,ub,uc,ma,mb,mc,za,zb,zc,?_⟩,e,f,g,l⟩
  intro i
  rw [l,rec_zero]

end

end LineBuild
