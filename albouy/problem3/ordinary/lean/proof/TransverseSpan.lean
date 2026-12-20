import TransverseAxes

/-! A fixed value under the three fields is fixed by every constant translation. -/
namespace Three.Transverse
noncomputable section
open ZPlane ZPlane.Body
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D A B F : K → K}
    {x r y d z u : K}
variable (M : P.Model ι.range)
include M


omit [CharZero K] in
lemma right_ne : P.r≠0 := by
  obtain ⟨D,d,_,_,w,_,_⟩ := M.free 0 1 0 0
  intro h
  rw [h,d.zero] at w
  exact zero_ne_one w

omit [CharZero K] in
lemma left_ne : P.y≠0 := by
  obtain ⟨D,d,_,_,_,w,_⟩ := M.free 0 0 1 0
  intro h
  rw [h,d.zero] at w
  exact zero_ne_one w

variable (f : Frame P ι.range A B F)
include f

lemma span (a : A u=0) (b : B u=0) (c : F u=0) (x r y d : K) :
    ∃ D, Shift P ι.range D x r y d ∧ D u=0 := by
  let j := (x/P.r+d/P.y)/2
  let k := (d/P.y-x/P.r)/4
  let l := -(r/P.x+y/P.d)/2
  let m := (y/P.d-r/P.x)/4
  have h := ((f.low.scale j).plus (f.first.scale k)).plus
    ((f.high.scale l).plus (f.second.scale m))
  have w := right_ne M
  have v := left_ne M
  have xx := M.good.xx
  have dd := M.good.dd
  have z : j*P.r+k*(-2*P.r)+(l*0+m*0)=x := by
    dsimp [j,k]; field_simp; ring
  have e : j*0+k*0+(l*(-P.x)+m*(-2*P.x))=r := by
    dsimp [l,m]; field_simp; ring
  have t : j*0+k*0+(l*(-P.d)+m*(2*P.d))=y := by
    dsimp [l,m]; field_simp; ring
  have s : j*P.y+k*(2*P.y)+(l*0+m*0)=d := by
    dsimp [j,k]; field_simp; ring
  rw [z,e,t,s] at h
  refine ⟨_,h,?_⟩
  simp only [bracket,a,b,c,f.low.law.zero,f.mid.law.zero,f.high.law.zero,
    sub_zero,mul_zero,add_zero]

lemma move (pr : Prime p) (a : A (P.table ι p)=0) (b : B (P.table ι p)=0)
    (c : F (P.table ι p)=0) : False := by
  apply prime_moves (P:=P) (ι:=ι) pr
  intro v
  obtain ⟨D,s,h⟩ := span M f a b c (ι (v 0)) (ι (v 1)) (ι (v 2)) (ι (v 3))
  refine ⟨D,s.law,fun x => s.kill _ ⟨x,rfl⟩,?_,h⟩
  intro i
  fin_cases i
  · exact s.dx
  · exact s.dr
  · exact s.dy
  · exact s.dd

end
end Three.Transverse
