module

public import LineBasis.Moments

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

open LinePencil

lemma ordered_flat (s : 2<u) (r : u<v) (k : ∀ i,0<m i) (h : Balanced m u v l)
    (d : 2≤v-u) (a : admits m u v t) (e : angle m u v t=0) :
    (m 0=m 3 ∧ m 1=m 2) ∨
    ∃ b c p q D z, Choice m (sites u v) (shape 1 t) b c p q D z := by
  let A:Axes:=⟨m,u,v,1,t,0,1,l,s,r,by ring_nf;exact one_ne_zero⟩
  have i: (sites u v) 1-(sites u v) 0 ≤ (sites u v) 3-(sites u v) 2:=by
    simpa [sites] using d
  rcases ordered (x:=sites u v) A.separate (free_unit (t:=t)) i (h.positive k s r)
      (contracted h) k (A.flat_tests h a e) with ⟨_,_,z⟩|p
  · exact .inl z
  exact .inr p

variable {X Y M : Label→ℝ} {b c r j D w η σ : ℝ}

lemma transport (q : Choice m (sites u v) (shape 1 t) b c r j D w)
    (sk : 0<σ) (sn : 0<η) (nz : δ≠0)
    (x : ∀ i,X i=σ*sites u v i)
    (y : ∀ i,Y i=p*sites u v i+δ*shape 1 t i)
    (mass : ∀ i,M i=η*m i) :
    Choice M X Y b c (δ*r/σ) (δ*j/σ) (σ*D) ((p+δ*w)/σ) := by
  have u₁ (i : Label) : X i-X 0=σ*(sites u v i-sites u v 0) := by
    rw [x,x]; ring
  have v₁ (i : Label) : Y i-Y 0=p*(sites u v i-sites u v 0)+δ*(shape 1 t i-shape 1 t 0) := by
    rw [y,y];ring
  refine ⟨⟨⟨q.hu,q.hv,q.nonline.imp (fun h=>div_ne_zero (mul_ne_zero nz h) sk.ne')
      (fun h=>div_ne_zero (mul_ne_zero nz h) sk.ne')⟩,mul_pos sk q.hd,
      ?_,?_,?_,?_,?_,?_⟩,q.stretch,?_,?_,q.alive,q.flat,q.bound⟩
  · rw [u₁,q.x1]
  · rw [u₁,q.x2,mul_assoc]
  · rw [u₁,q.x3,mul_assoc]
  · rw [v₁,q.x1,q.y1]
    field_simp
  · rw [v₁,q.x2,q.y2]
    field_simp
    ring
  · rw [v₁,q.x3,q.y3]
    field_simp
    ring
  · obtain ⟨a,o,f⟩:=q.masses
    exact ⟨η*a,mul_pos sn o,fun i=>by rw [mass,f,mul_assoc]⟩
  obtain ⟨a,o,f,l⟩:=q.angle
  refine ⟨δ*a/σ,div_ne_zero (mul_ne_zero nz o) sk.ne',?_,?_⟩
  · rw [f];ring
  rw [l];ring

end LineBasis
