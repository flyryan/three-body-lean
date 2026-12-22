import LineBranchFinite

/-! The same average supplies all the local readings, with additional individual bounds. -/
namespace Three.LineBranch
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x A B : E} {i : K →+* E} {a b c : K}
  {X U F : Fin (n+1) → E}


def BoundedAt (P : LineValue.Point K E) (H : E → E) (z : E)
    (F : Fin (n+1) → E) (d : K) :=
  ∀ j, Value P (z*F j) (2*d) ∧
    (z*F j-P.i (2*d))/z∈P.S ∧ H (z*F j)/z∈P.S

structure Side (P : LineValue.Point K E) (D : E → E) (s : E)
    (F : Fin (n+1) → E) (b c : K) : Prop where
  localData : Data P (logD D s) s
  bound : BoundedAt P (logD D s) s F (b+c)
  mean : ∃ X : K, Reading P (logD D s) s (s*avg F) (2*(b+c)) X (c*(X-2*c)/(b+c))

structure Far (P : LineValue.Point K E) (D : E → E) (s : E)
    (F : Fin (n+1) → E) (a b c : K) (w : ℚ) : Prop where
  localData : Data P (logD D (1+s)) (1+s)
  nonneg : 0≤w
  atMost : w≤1
  resonance : 0<w → (a-c)*(5*a-4*b+5*c)=0
  mean : ∃ X : K, Reading P (logD D (1+s)) (1+s) ((1+s)*avg F)
    (LineWall.cap a c (w:K)) X (term a b c (w:K) X)
  bound : w=0 → BoundedAt P (logD D (1+s)) (1+s) F (a+c)

theorem side (r : ListEq P.i D s a b c X U F) (l : Law D) (h : D s=1)
    (u : Data P (logD D s) s) (m : b+c≠0) (k : 14*a+5*(b+c)≠0) :
    Side P D s F b c := by
  have w := fun j => LineForce.adjacent l h u (r j) m k
  refine ⟨u,?_,?_⟩
  · intro j
    obtain ⟨_,t⟩ := w j
    exact ⟨t.leading,t.start.reg,t.rate⟩
  rw [←avg_mul]
  exact fractional u.law w

theorem far (r : ListEq P.i D s a b c X U F) (l : Law D) (h : D s=1) (o : s≠0)
    (u : Data P (logD D (1+s)) (1+s)) (m : a+c≠0) :
    ∃ w, Far P D s F a b c w := by
  have k : ∀ j, Alternatives P (logD D (1+s)) (1+s) ((1+s)*F j) a b c :=
    fun j => LineForce.far l h o u (r j) m
  obtain ⟨w,y,g,n,t,i,b'⟩ := LineAverage.outer m u.law k
  rw [avg_mul] at i
  exact ⟨w,u,g,n,t,⟨y,i⟩,b'⟩

end
end Three.LineBranch
