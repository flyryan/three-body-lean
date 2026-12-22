import ExitRateEach

/-! Adding force components with any fixed coefficients. -/
namespace Three.ExitRate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitForce 
variable {E : Type} [Field E] [CharZero E] {s x y z r u v w a b c d : E} {D W : E → E} {k : ℝ →+* E}


def integrable (D : E → E) (s x : E) := ∃ y,rigid D s y ∧ D y=x

omit [CharZero E] in
lemma integrable.add (l : Law D) (q : integrable D s x) (w : integrable D s y) :
    integrable D s (x+y) := by
  obtain ⟨a,h,rfl⟩:=q
  obtain ⟨b,p,rfl⟩:=w
  exact ⟨_,h.add p,l.add _ _⟩

omit [CharZero E] in
lemma integrable.mul (l : Law D) (q : integrable D s x) (w : D y=0) :
    integrable D s (y*x) := by
  obtain ⟨a,h,rfl⟩:=q
  exact ⟨_,(constants s w).mul h,by rw [prodD l,w,zero_mul,zero_add]⟩

lemma integrable.of_line (l : Law D) (t : D s=1) (a₀ : D a=0) (b₀ : D b=0)
    (u₀ : D u=0) (v₀ : D v=0) (q : r^2=normSq s a b) (n : r≠0) (h : b≠0) :
    integrable D s (term s r u v) :=
  ⟨_,prim_fixed s a₀ b₀ u₀ v₀ q n h,primitive l t a₀ b₀ u₀ v₀ q n h⟩

omit [CharZero E] in
lemma integrable.rate (l : Law D) (q : integrable D s (D u)) : rigid D s u := by
  obtain ⟨y,w,d⟩:=q
  have e:=constants s (show D (u-y)=0 by rw [l.sub,d,sub_self])
  simpa only [sub_add_cancel] using e.add w

end
end Three.ExitRate
