module

public import LinePath.Slope

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

variable {F G U Z : ℝ→ℝ}

lemma OnLine.transfer (f : OnLine n F) (h : ∀a:ℝ, a≠0 → G a=F a) :
    OnLine n G := by
  obtain ⟨p,hp,e⟩:=f
  exact ⟨p,hp,fun a ha=>(h a ha).trans (e a ha)⟩

lemma OnLine.down (f : OnLine n F) (s : ℝ) : OnLine n (fun a=>(0-F a)/s) := by
  obtain ⟨p,hp,e⟩:=f
  refine ⟨p*C (-s⁻¹),?_,fun a ha=>?_⟩
  · exact (natDegree_mul_le).trans (by simpa using hp)
  · dsimp only
    rw [e a ha,eval_mul,eval_C,div_eq_mul_inv];ring

lemma OnLine.raise (f : OnLine n F) : OnLine (n+1) (fun a=>a*F a) := by
  obtain ⟨p,hp,e⟩:=f
  refine ⟨X*p,?_,fun a ha=>?_⟩
  · exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
  · dsimp only
    rw [e a ha,eval_mul,eval_X]

lemma OnLine.straight (u : OnLine 1 U) :
    ∃ x y : ℝ, ∀ a:ℝ, a≠0 → U a=x+a*y := by
  obtain ⟨p,hp,e⟩:=u
  refine ⟨p.coeff 0,p.coeff 1,fun a ha=>?_⟩
  rw [e a ha,expansion hp]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero];ring

lemma OnLine.parabola (z : OnLine 2 Z) :
    ∃ x y t : ℝ, ∀ a:ℝ, a≠0 → Z a=x+a*y+a^2*t := by
  obtain ⟨p,hp,e⟩:=z
  refine ⟨p.coeff 0,p.coeff 1,p.coeff 2,fun a ha=>?_⟩
  rw [e a ha,expansion hp]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero];ring

lemma curve (f : Frame d flat) (h : 4+k≤n) (i : Index flat n k)
    (u v z x y : ℝ) (hf : flat → u=0 ∧ v=0) :
    OnLine (n-4-k) (fun a=>Rate d n k a 1 (u+a*v) (z+a*x+a^2*y)) := by
  simpa only [zero_add,mul_one,OnLine] using
    degree f h i 0 1 u v z x y (.inr one_ne_zero) hf

lemma slice (f : Frame d flat) (h : 4+k≤n) (i : Index flat n k)
    {a : ℝ} (ha : a≠0) (u v z x y : ℝ) (hf : flat → u=0 ∧ v=0) :
    Everywhere (n-4-k) (fun t=>Rate d n k a 1 (u+t*v) (z+t*x+t^2*y)) := by
  simpa only [add_zero,mul_zero,Everywhere,ha,ne_eq,not_false_eq_true,true_implies] using
    degree f h i a 0 u v z x y (.inl ha) hf

/-- The pitch has weight one and the squared speed has weight two. -/
structure Good (flat : Prop) (U : ℝ→ℝ) : Prop where
  small : OnLine 1 U
  zero : flat → ∀ a:ℝ, a≠0 → U a=0

lemma Good.write (u : Good flat U) :
    ∃ x y : ℝ, (flat → x=0 ∧ y=0) ∧ ∀ a:ℝ, a≠0 → U a=x+a*y := by
  by_cases g : flat
  · exact ⟨0,0,fun _=>⟨rfl,rfl⟩,fun a ha=>by simp [u.zero g a ha]⟩
  obtain ⟨x,y,he⟩:=u.small.straight
  exact ⟨x,y,fun p=>(g p).elim,he⟩

lemma Good.trace (u : Good flat U) (f : Frame d flat) (h : 4+k≤n) (i : Index flat n k)
    (z : OnLine 2 Z) : OnLine (n-4-k) (fun a=>Rate d n k a 1 (U a) (Z a)) := by
  obtain ⟨b,c,e,s⟩:=u.write
  obtain ⟨l,r,t,v⟩:=z.parabola
  exact (curve f h i b c l r t e).transfer fun a ha=>by rw [s a ha,v a ha]

end LinePath
