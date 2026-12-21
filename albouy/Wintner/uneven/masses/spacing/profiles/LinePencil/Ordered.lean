module

public import LinePencil.Lower

@[expose] public section
noncomputable section
namespace LinePencil
open Four LineMoment
open scoped Matrix Classical

open Strait
variable {m x y : Label→ℝ} {u v p q d t k : ℝ}

lemma ready (h : Chart x y u v p q d t) (hk : 0<k) (g : contracts m x k) :
    check u v m=0 ∧ 0<force u v 0 m 0-force u v 0 m 1 := by
  have a:=central h g 0 1
  have b:=central h g 2 0
  rw [h.x1] at a
  rw [show x 0-x 2= -(d*(1+u)) by linear_combination -h.x2] at b
  constructor
  · unfold check defect
    linear_combination (1+u)*a+b
  rw [a]
  have hd:=h.hd
  have c:=size_pos h.hu h.hv
  positivity

open LineSign
structure Choice (m x y : Label→ℝ) (u v p q d t : ℝ) : Prop extends LineMoment.Chart x y u v p q d t where
  stretch : 1<v
  masses : ∃ ρ : ℝ, 0<ρ ∧ ∀ i,m i=ρ*ray u v i
  angle : ∃ r : ℝ, r≠0 ∧ p=r*xp u v ∧ q=r*xq u v
  alive : ∀ i,W u v i≠0
  flat : 0<Pencil.atPoint u v Pencil.flat
  bound : ∀ X : ℝ, 0<Pencil.quadratic u v X ∨ Pencil.cubic u v X<0

lemma decide_ordered (h : Chart x y u v p q d t) (hk : 0<k) (g : contracts m x k)
    (hm : ∀ i,0<m i) (z : tests m x y) (hv : 1≤v) :
    (v=1 ∧ p=q ∧ m 0=m 3 ∧ m 1=m 2) ∨ Choice m x y u v p q d t := by
  obtain ⟨a,b,c,e,f,j,r⟩:=table h.toShape hm rfl (extract h z)
  rcases hv.eq_or_lt with e₁|e₁
  · exact .inl ⟨e₁.symm,r.symmetric e₁.symm⟩
  obtain ⟨t₀,t₁⟩:=ready h hk g
  have g₁:=mass_scale h.hu h.hv t₀ t₁ r.masses
  have g₂:=test e₁ h.hu hm t₀ t₁ r.masses
  obtain ⟨α,d₀,d₁,d₂,d₃⟩:=r.scale
  refine .inr ⟨h,e₁,g₁,⟨α,d₀,d₁,d₂⟩,?_,g₂.1,g₂.2⟩
  have a₀:=r.active
  intro i y₀
  have j₀:=d₃ i
  rw [y₀,mul_zero] at j₀
  rcases labels i with rfl|rfl|rfl|rfl
  · exact a₀.1 j₀
  · exact a₀.2.1 j₀
  · exact a₀.2.2.1 j₀
  · exact a₀.2.2.2 j₀

theorem ordered (s : StrictMono x) (n : notLine x y)
    (d : x 1-x 0≤x 3-x 2) (hk : 0<k) (g : contracts m x k)
    (hm : ∀ i,0<m i) (z : tests m x y) :
    (x 3-x 2=x 1-x 0 ∧ y 3-y 2=y 1-y 0 ∧ m 0=m 3 ∧ m 1=m 2) ∨
    ∃ u v p q d t, Choice m x y u v p q d t := by
  obtain ⟨u,v,p,q,D,t,h⟩:=chart s n
  have b : 1≤v:=by
    apply le_of_mul_le_mul_left _ h.hd
    linear_combination d+h.x3-h.x2-h.x1
  rcases decide_ordered h hk g hm z b with ⟨rfl,rfl,k₀⟩|c
  · refine .inl ⟨?_,?_,k₀⟩
    · linear_combination h.x3-h.x2-h.x1
    · linear_combination h.y3-h.y2-h.y1
  exact .inr ⟨_,_,_,_,_,_,c⟩

#print axioms ordered

end LinePencil
