import LockModel

namespace Three.Locked
noncomputable section
open Filter Topology
abbrev Curve := ℝ → ℝ → ℝ
variable {f g : Curve} {x y u v p q d e : ℝ}

/-! At (0,0) take the derivative in the second variable first. No
interchange theorem for mixed partial derivatives is needed. -/

structure Mixed (f : Curve) (x p u d : ℝ) : Prop where
  at0 : f 0 0=x
  left : HasDerivAt (fun t=>f t 0) p 0
  right : ∃ y : ℝ → ℝ, y 0=u ∧ HasDerivAt y d 0 ∧
    ∀ᶠ t in 𝓝 0,HasDerivAt (f t) (y t) 0

namespace Mixed

lemma constant (x : ℝ) : Mixed (fun _ _=>x) x 0 0 0 :=
  ⟨rfl,hasDerivAt_const _ _,fun _=>0,rfl,hasDerivAt_const _ _,
    Eventually.of_forall fun _=>hasDerivAt_const _ _⟩

lemma affine (x p u : ℝ) : Mixed (fun a b=>x+(a*p+b*u)) x p u 0 := by
  refine ⟨by ring,?_,fun _=>u,rfl,hasDerivAt_const _ _,?_⟩
  · simpa using (((hasDerivAt_id' (0:ℝ)).mul_const p).add_const (0*u)).const_add x
  · exact Eventually.of_forall fun t=>by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add (t*p)).const_add x

lemma left_ne (a : Mixed f x p u d) (n : x≠0) : ∀ᶠ t in 𝓝 0, f t 0≠0 :=
  a.left.continuousAt.eventually_ne (by simpa only [a.at0] using n)

lemma read (a : Mixed f x p u d) (h : ℝ→ℝ)
    (v : ∀ᶠ t in 𝓝 0, HasDerivAt (f t) (h t) 0) : HasDerivAt h d 0 := by
  obtain ⟨_,_,j,w⟩:=a.right
  exact j.congr_of_eventuallyEq (by filter_upwards [v,w] with t r s;exact r.unique s)

lemma values (a : Mixed f x p u d) {x' p' u' d' : ℝ}
    (e : x=x') (i : p=p') (j : u=u') (k : d=d') : Mixed f x' p' u' d' := by
  rwa [←e,←i,←j,←k]

lemma replace (a : Mixed f x p u d)
    (h : ∀ᶠ t in 𝓝 0, ∀ᶠ s in 𝓝 0,g t s=f t s) : Mixed g x p u d := by
  obtain ⟨y,i,j,k⟩:=a.right
  refine ⟨h.self_of_nhds.self_of_nhds.trans a.at0,
    a.left.congr_of_eventuallyEq ?_,y,i,j,?_⟩
  · filter_upwards [h] with t r
    exact r.self_of_nhds
  · filter_upwards [h,k] with t r v
    exact v.congr_of_eventuallyEq r

lemma add (a : Mixed f x p u d) (b : Mixed g y q v e) :
    Mixed (fun t s=>f t s+g t s) (x+y) (p+q) (u+v) (d+e) := by
  obtain ⟨i,h,j,k⟩:=a.right
  obtain ⟨m,r,s,l⟩:=b.right
  refine ⟨by rw [a.at0,b.at0], a.left.add b.left, i+m, by simp only [Pi.add_apply,h,r],j.add s,?_⟩
  filter_upwards [k,l] with t z w
  exact z.add w

lemma neg (a : Mixed f x p u d) : Mixed (fun t s=> -f t s) (-x) (-p) (-u) (-d) := by
  obtain ⟨i,h,j,k⟩:=a.right
  refine ⟨by rw [a.at0],a.left.neg,-i,by simp only [Pi.neg_apply,h],j.neg,?_⟩
  filter_upwards [k] with t z
  exact z.neg

lemma sub (a : Mixed f x p u d) (b : Mixed g y q v e) :
    Mixed (fun t s=>f t s-g t s) (x-y) (p-q) (u-v) (d-e) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

lemma mul (a : Mixed f x p u d) (b : Mixed g y q v e) :
    Mixed (fun t s=>f t s*g t s) (x*y) (p*y+x*q) (u*y+x*v) (d*y+u*q+(p*v+x*e)) := by
  obtain ⟨i,h,j,k⟩:=a.right
  obtain ⟨m,r,s,l⟩:=b.right
  refine ⟨by rw [a.at0,b.at0],?_,fun t=>i t*g t 0+f t 0*m t,
    by simp only [a.at0,b.at0,h,r],?_,?_⟩
  · simpa only [a.at0,b.at0] using! a.left.mul b.left
  · simpa only [a.at0,b.at0,h,r] using! (j.mul b.left).add (a.left.mul s)
  · filter_upwards [k,l] with t z w
    exact z.mul w

lemma scale (a : Mixed f x p u d) (k : ℝ) :
    Mixed (fun t s=>k*f t s) (k*x) (k*p) (k*u) (k*d) := by
  simpa only [zero_mul,zero_add] using (constant k).mul a

lemma sqr (a : Mixed f x p u d) :
    Mixed (fun t s=>(f t s)^2) (x^2) (2*x*p) (2*x*u) (2*(p*u+x*d)) := by
  simp only [sq]
  exact (a.mul a).values rfl (by ring) (by ring) (by ring)

end Mixed

end
end Three.Locked
