import UmbilicNormal

/-! Shape dynamics in three homogeneous coordinates. All constants are
specified as such for every derivation over the real base. No equation
or velocity dependence is encoded in the constants. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E]
abbrev I := Fin 3

def total {A : Type} [Add A] (u : I → A) := u 0+u 1+u 2

structure Model (E : Type) where
  x : V E
  v : V E
  ρ : E
  K : E
  h : E
  p : I → V E
  L : I → E
  k : I → E
  r : I → E

namespace Model

variable (m : Model E)
def U := total (fun i => m.k i/m.r i)
def f (i : I) := m.L i*m.k i/(m.r i)^3
def force := total (fun i => m.f i • (m.x-m.ρ • m.p i))
def g := total (fun i => m.f i • m.p i)
def N (q : V E) := total (fun i => m.f i * (q ⋆₃ m.x-m.ρ*(q ⋆₃ m.p i)))

structure Geometry (c : ℝ →+* E) : Prop where
  hh : Rigid c m.h
  lp : ∀ i, Fixed c (m.p i)
  ll : ∀ i, Rigid c (m.L i)
  lk : ∀ i, Rigid c (m.k i)
  unit : ∀ i, m.p i ⋆₃ m.p i=1
  flat : ∀ i, m.p i 2=0
  split : ∀ i j, i≠j → (m.p i ×₃ m.p j) 2≠0
  size : m.x ⋆₃ m.x=m.ρ^2
  tri : m.x 2≠0
  length : ∀ i, m.r i ^ 2=m.L i*(m.ρ-m.p i ⋆₃ m.x)
  mass : m.K=2*(m.h+m.U)
  kinetic : m.v ⋆₃ m.v=4*m.ρ*m.K

structure Positive [LinearOrder E] [IsStrictOrderedRing E] : Prop where
  rho : 0<m.ρ
  coeff : ∀ i, 0<m.L i
  coupling : ∀ i, 0<m.k i
  length : ∀ i, 0<m.r i

structure Motion (c : ℝ →+* E) (F : E → E) : Prop where
  time : Delta c F
  speed : F ∘ m.x=m.v
  virial : F (F m.ρ)=2*m.K-2*m.U
  acceleration : F ∘ m.v=(F m.ρ/m.ρ) • m.v-(2*m.K/m.ρ) • m.x-(2:E) • m.force

structure Variation (c : ℝ →+* E) (Z : E → E) : Prop where
  move : Delta c Z
  fixed : Z ∘ m.x=0
  active : Z ∘ m.v≠0

lemma normal (n) : n ⋆₃ m.force=m.N n := by
  simp only [force,N,total,dot_add,dot_mul,dot_sub]

end Model
end
end Three.Umbilic
