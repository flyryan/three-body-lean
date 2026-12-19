module

public import Sail.Cone

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

variable {a b c : ℝ} {f : ℝ → ℝ → ℝ}

def regular (a b c : ℝ) := ¬(a=0 ∧ b=0 ∧ c=0)

def along (f : ℝ → ℝ → ℝ) := ∀ s x y, f (s*x) (s*y)=s*f x y

lemma along.flat (h : along f) {x y u v p q : ℝ} (e : x≠0 ∨ y≠0) (t : x*v-y*u=0)
    (d : f x y=p*x+q*y) : f u v=p*u+q*v := by
  obtain ⟨s,rfl,rfl⟩ := scalar e t
  rw [h,d]
  ring

/-- On the zeros of a nontrivial homogeneous quadratic, every function
    homogeneous of degree one agrees with a linear form. -/
theorem interpolate (r : regular a b c) (h : along f) :
    ∃ p q : ℝ, ∀ x y, a*x^2+b*x*y+c*y^2=0 → f x y=p*x+q*y := by
  by_cases e : ∃ x y : ℝ, (x≠0 ∨ y≠0) ∧ a*x^2+b*x*y+c*y^2=0
  · obtain ⟨x,y,g,t⟩ := e
    by_cases d : ∃ u v, x*v-y*u≠0 ∧ a*u^2+b*u*v+c*v^2=0
    · obtain ⟨u,v,z,s⟩ := d
      obtain ⟨p,q,i,j⟩ := span_two (h:=f x y) (h':=f u v) z
      refine ⟨p,q,fun l k w=>?_⟩
      by_cases n : x*k-y*l=0
      · exact h.flat g n i
      have m : u*k-v*l=0 := by
        by_contra o
        exact r (three_roots t s w z n o)
      exact h.flat (by by_contra! o; exact z (by simp [o])) m j
    obtain ⟨p,q,i⟩ : ∃ p q : ℝ, f x y=p*x+q*y := by
      rcases g with n|n
      · exact ⟨f x y/x,0,by rw [div_mul_cancel₀ _ n,zero_mul,add_zero]⟩
      exact ⟨0,f x y/y,by rw [div_mul_cancel₀ _ n,zero_mul,zero_add]⟩
    exact ⟨p,q,fun u v z=>h.flat g (by by_contra n;exact d ⟨u,v,n,z⟩) i⟩
  refine ⟨0,0,fun x y z=>?_⟩
  have k : x=0 ∧ y=0 := by by_contra! n;exact e ⟨x,y,or_iff_not_imp_left.mpr (by simpa),z⟩
  simpa only [k.1,k.2,zero_mul,add_zero] using h 0 x y

end Sail
