import ExitLawFinal

/-! Two independent centered impulses in a plane of the positions. The zero normal allows arbitrary spatial impulses. -/
namespace Three.RateFibre
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot}


abbrev PairV := V ℝ × V ℝ

def torque (q : Triple) (z : PairV) := (q.b-q.a) ×₃ z.1+(q.c-q.b) ×₃ z.2
def power (u : Triple) (z : PairV) := (u.b-u.a) ⋆₃ z.1+(u.c-u.b) ⋆₃ z.2

def legal (q : Triple) (n : V ℝ) (z : PairV) :=
  torque q z=0 ∧ z.1 ⋆₃ n=0 ∧ z.2 ⋆₃ n=0

lemma scale (u : Triple) (r : ℝ) (z : PairV) : power u (r • z)=r*power u z := by
  simp only [power,Prod.smul_fst,Prod.smul_snd,dot_mul,mul_add]

lemma sum (u : Triple) (z w : PairV) : power u (z+w)=power u z+power u w := by
  simp only [power,Prod.fst_add,Prod.snd_add,dot_add];ring

lemma legal.scale {z : PairV} (h : legal q n z) (a : ℝ) : legal q n (a • z) := by
  simp only [legal,torque,Prod.smul_fst,Prod.smul_snd,cross_scaled,←smul_add,mul_dot]
  exact ⟨(congrArg (a • ·) h.1).trans (smul_zero _),
    by rw [h.2.1,mul_zero],by rw [h.2.2,mul_zero]⟩

lemma legal.sum {z w : PairV} (h : legal q n z) (k : legal q n w) : legal q n (z+w) := by
  simp only [legal,torque,Prod.fst_add,Prod.snd_add,cross_sum,add_dot]
  refine ⟨?_,by rw [h.2.1,k.2.1,zero_add],by rw [h.2.2,k.2.2,zero_add]⟩
  rw [add_add_add_comm]
  exact (congrArg₂ (·+·) h.1 k.1).trans (zero_add _)

lemma silent (a : q.apart) (h : inPlane n (q,u)) :
    ∃ w : PairV,legal q n w ∧ power u w=0 ∧ w≠0 := by
  let x : PairV := (q.b-q.a,0)
  let y : PairV := (0,q.c-q.b)
  have hx : legal q n x := ⟨by simp [torque,x,cross_self,cross_zero],h.1,zero_dot _⟩
  have hy : legal q n y := ⟨by simp [torque,y,cross_self,cross_zero],zero_dot _,h.2.1⟩
  have nx := sub_ne_zero.mpr a.1.symm
  have ny := sub_ne_zero.mpr a.2.1.symm
  by_cases b : power u x=0
  · exact ⟨x,hx,b,fun t=>nx (congrArg Prod.fst t)⟩
  refine ⟨(-power u y) • x+power u x • y,(hx.scale _).sum (hy.scale _),?_,?_⟩
  · rw [sum,scale,scale];ring
  intro e
  apply smul_ne_zero b ny
  simpa only [x,y,Prod.snd_add,Prod.smul_snd,smul_zero,zero_add,Prod.snd_zero]
    using congrArg Prod.snd e

end
end Three.RateFibre
