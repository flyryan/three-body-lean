import TransverseConstant

/-! Three vector fields and two brackets generate independent planar translations. -/
namespace Three.Transverse
noncomputable section
open ZPlane ZPlane.Body
variable {K k : Type*} [Field K] [Field k] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D A B F : K → K}
    {x r y d z u : K}
variable {S : Subring K} {a b c f : K}


structure Shift (P : Body K) (S : Subring K) (D : K → K) (a b c f : K) : Prop where
  law : Law D
  kill : ∀ v∈S, D v=0
  dx : D P.x=a
  dr : D P.r=b
  dy : D P.y=c
  dd : D P.d=f

lemma choose_shift (M : P.Model S) (a b c f : K) :
    ∃ D, Shift P S D a b c f := by
  obtain ⟨D,l,s,h,j,i,t⟩ := M.free a b c f
  exact ⟨D,l,s,h,j,i,t⟩

lemma Shift.plus (s : Shift P S A x r y d) (t : Shift P S B a b c f) :
    Shift P S (fun v => A v+B v) (x+a) (r+b) (y+c) (d+f) :=
  ⟨s.law.plus t.law,fun v h => by rw [s.kill v h,t.kill v h,add_zero],
    by rw [s.dx,t.dx],by rw [s.dr,t.dr],by rw [s.dy,t.dy],by rw [s.dd,t.dd]⟩

lemma Shift.scale (s : Shift P S A x r y d) (z : K) :
    Shift P S (fun v => z*A v) (z*x) (z*r) (z*y) (z*d) :=
  ⟨s.law.scale z,fun v h => by rw [s.kill v h,mul_zero],by rw [s.dx],
    by rw [s.dr],by rw [s.dy],by rw [s.dd]⟩

structure Frame (P : Body K) (S : Subring K) (A B F : K → K) : Prop where
  low : Shift P S A P.r 0 0 P.y
  mid : Shift P S B (-P.x) P.r (-P.y) P.d
  high : Shift P S F 0 (-P.x) (-P.d) 0

lemma frame (M : P.Model S) : ∃ A B F, Frame P S A B F := by
  obtain ⟨A,a⟩ := choose_shift M P.r 0 0 P.y
  obtain ⟨B,b⟩ := choose_shift M (-P.x) P.r (-P.y) P.d
  obtain ⟨F,e⟩ := choose_shift M 0 (-P.x) (-P.d) 0
  exact ⟨A,B,F,a,b,e⟩

lemma Frame.first (s : Frame P S A B F) :
    Shift P S (bracket A B) (-2*P.r) 0 0 (2*P.y) := by
  have a := s.low
  have b := s.mid
  refine ⟨law_bracket a.law b.law,?_,?_,?_,?_,?_⟩
  · intro v h; rw [bracket,a.kill v h,b.kill v h,a.law.zero,b.law.zero,sub_zero]
  all_goals simp only [bracket,a.dx,a.dr,a.dy,a.dd,b.dx,b.dr,b.dy,b.dd,a.law.neg,
    b.law.zero]; ring

lemma Frame.second (s : Frame P S A B F) :
    Shift P S (bracket F B) 0 (-2*P.x) (2*P.d) 0 := by
  have a := s.high
  have b := s.mid
  refine ⟨law_bracket a.law b.law,?_,?_,?_,?_,?_⟩
  · intro v h; rw [bracket,a.kill v h,b.kill v h,a.law.zero,b.law.zero,sub_zero]
  all_goals simp only [bracket,a.dx,a.dr,a.dy,a.dd,b.dx,b.dr,b.dy,b.dd,a.law.neg,
    b.law.neg,b.law.zero]; ring

end
end Three.Transverse
