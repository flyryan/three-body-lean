import Similarity
import Momenta

/-! Rates of generators, including simultaneous changes of mass and
length units. This permits a statement involving only mass ratios. -/
namespace Three.RealPhase
noncomputable section

section Comm
variable {A : Type} [CommRing A] {D : A → A} {x y a b : A}
def Rate (D : A → A) (a x : A) := D x=a*x

namespace Rate
lemma add (h : Rate D a x) (d : Law D) (k : Rate D a y) : Rate D a (x+y) := by
  rw [Rate,d.add,h,k,mul_add]
lemma sub (h : Rate D a x) (d : Law D) (k : Rate D a y) : Rate D a (x-y) := by
  rw [Rate,d.sub,h,k,mul_sub]
lemma neg (h : Rate D a x) (d : Law D) : Rate D a (-x) := by
  rw [Rate,d.neg,h,mul_neg]
lemma prod (h : Rate D a x) (d : Law D) (k : Rate D b y) : Rate D (a+b) (x*y) := by
  rw [Rate,prodD d,h,k];ring
lemma cube (h : Rate D a x) (d : Law D) : Rate D (3*a) (x^3) := by
  rw [Rate,powerD d,h];ring
lemma inv (h : Rate D a x) (d : Law D) (eq : x*y=1) : Rate D (-a) y := by
  have w := congrArg D eq
  rw [prodD d,h,d.one] at w
  apply (show IsUnit x from ⟨⟨x,y,eq,(mul_comm y x).trans eq⟩,rfl⟩).mul_left_cancel
  linear_combination w
lemma shift (h : Rate D a x) (r : a=b) : Rate D b x := r ▸ h
lemma inverse {K : Type} [Field K] {d : K → K} {c f : K}
    (h : Rate d c f) (k : Law d) (n : f≠0) : Rate d (-c) f⁻¹ :=
  h.inv k (mul_inv_cancel₀ n)
lemma to_vector {ω v} (h : Rate D a x) (d : Law D) (k : Moves D b ω v) :
    Moves D (b+a) ω (x • v) := k.product d h
end Rate

lemma Moves.shift (h : Moves D a ω v) (r : a=b) : Moves D b ω v := r ▸ h
end Comm

namespace Data

/-- s,t are infinitesimal weights of positions and velocities and α
is the common weight of the masses. The weight of G is s+2t−α. -/
structure Parameters (m : Data) (δ : ℝ → ℝ) (α s t : ℝ) : Prop where
  law : Law δ
  one : Rate δ α m.m₁
  two : Rate δ α m.m₂
  three : Rate δ α m.m₃
  grav : Rate δ (s+2*t-α) m.G

namespace Parameters
variable {m : Data} {δ : ℝ → ℝ} {α s t : ℝ} (p : m.Parameters δ α s t)
include p
lemma i : Rate δ (-α) m.m₁⁻¹ := p.one.inverse p.law m.h₁.ne'
lemma j : Rate δ (-α) m.m₂⁻¹ := p.two.inverse p.law m.h₂.ne'
lemma k : Rate δ (-α) m.m₃⁻¹ := p.three.inverse p.law m.h₃.ne'
lemma det : Rate δ (-α + -α) m.det :=
  ((p.i.prod p.law p.j).add p.law (p.i.prod p.law p.k)).add p.law (p.j.prod p.law p.k)
lemma det_inv : Rate δ (2*α) m.det⁻¹ := (p.det.inverse p.law m.det_pos.ne').shift (by ring)
lemma cl (e) : Rate δ (-α) (m.cl e) := by
  cases e
  · exact p.i.add p.law p.j
  · exact p.j.neg p.law
  · exact p.i
lemma cr (e) : Rate δ (-α) (m.cr e) := by
  cases e
  · exact p.j.neg p.law
  · exact p.j.add p.law p.k
  · exact p.k
lemma coupling (e) : Rate δ (s+2*t+α) (m.coupling e) := by
  cases e
  · exact ((p.grav.prod p.law p.one).prod p.law p.two).shift (by ring)
  · exact ((p.grav.prod p.law p.two).prod p.law p.three).shift (by ring)
  · exact ((p.grav.prod p.law p.one).prod p.law p.three).shift (by ring)
end Parameters
end Data

namespace Similar
variable {δ : ℝ → ℝ} {s t : Phase} {ω : V Phase} {D : Phase → Phase} (h : Similar δ s t ω D)
include h
lemma inverse (e) : Rate D (-s) (invVar e) :=
  (show Rate D s _ from h.length e).inv h.law (inverses e)
lemma scale {k r} (a : Rate δ k r) : Rate D (sc k) (sc r) := by
  rw [Rate,h.real,a,map_mul]
end Similar
end
end Three.RealPhase
