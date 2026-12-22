import MarkedAction

/-! The four planar positions, the edge directions and their
lengths. No order structure or complex conjugation is used. -/
namespace Three.ZPlane
noncomputable section
open SquareClasses
variable {K E : Type*} [Field K] [Field E]

structure Body (K : Type*) where
  x : K
  r : K
  y : K
  d : K
  a : Fin 3 → K
  b : Fin 3 → K
  ρ : Fin 3 → K
  κ : Fin 3 → K
  h : K

namespace Body
variable (P : Body K)

def map (i : K →+* E) : Body E :=
  ⟨i P.x,i P.r,i P.y,i P.d,i ∘ P.a,i ∘ P.b,i ∘ P.ρ,i ∘ P.κ,i P.h⟩

def inertia := P.x*P.y+P.r*P.d
def ξ (i) := P.a i*P.x+P.b i*P.r
def η (i) := P.a i*P.y+P.b i*P.d
def Jξ (i) := P.a i*P.r-P.b i*P.x
def Jη (i) := P.a i*P.d-P.b i*P.y
def q (i) := P.ρ i*P.ρ i
def dot (i j) := P.a i*P.a j+P.b i*P.b j
def det (i j) := P.a i*P.b j-P.b i*P.a j
def potential := tri fun i => P.κ i/P.ρ i
def w := 2*(P.h+P.potential)/P.inertia

def l (z : K) (i) := P.a i+P.b i*z
def m (z : K) (i) := P.b i-P.a i*z
def t (z : K) := P.r-z*P.x
def s (z : K) := P.y+z*P.d
def u (z : K) (i) := P.l z i*P.t z
def v (z : K) (i) := P.m z i*P.s z
def collision (z : K) (i j) := P.u z i*P.η j-P.v z j*P.ξ i
def discr (i j) := -4*P.ξ i*P.η j*P.Jξ j*P.Jη i

structure Shape : Prop where
  sa : P.a 2=P.a 0+P.a 1
  sb : P.b 2=P.b 0+P.b 1
  det : ∀ i j, i≠j → P.det i j≠0
  dot : ∀ i j, P.dot i j≠0
  nk : ∀ i, P.κ i≠0
  sq : ∀ i, P.q i=P.ξ i*P.η i

/-- All properties recorded here are identities or inequalities on
position space, independent of the choice of coordinates for velocities. -/
structure Good : Prop extends P.Shape where
  nr : ∀ i, P.ρ i≠0
  nx : ∀ i, P.ξ i≠0
  ny : ∀ i, P.η i≠0
  jx : ∀ i, P.Jξ i≠0
  jy : ∀ i, P.Jη i≠0
  ni : P.inertia≠0
  xx : P.x≠0
  dd : P.d≠0
  diff : P.q 2≠P.q 1

structure Constants (B : Subring K) : Prop where
  field : FieldInside B
  a : ∀ i, P.a i∈B
  b : ∀ i, P.b i∈B
  k : ∀ i, P.κ i∈B
  h : P.h∈B

structure Inside (B : Subring K) (S : Subring K) : Prop where
  sub : B ≤ S
  x : P.x∈S
  r : P.r∈S
  y : P.y∈S
  d : P.d∈S
  field : FieldInside S

structure Model (B : Subring K) : Prop extends P.Shape, P.Constants B where
  generate : ∀ S, P.Inside B S → (∀ i, P.ρ i∈S) → ∀ x, x∈S
  free : ∀ a b c d : K, ∃ D, Law D ∧ (∀ z∈B, D z=0) ∧
    D P.x=a ∧ D P.r=b ∧ D P.y=c ∧ D P.d=d

variable {P} {B S : Subring K}

lemma Model.generated (M : P.Model B) (h : P.Inside B S) : ZPlane.generated S P.ρ :=
  fun _ inc r f => M.generate _ ⟨h.sub.trans inc,inc h.x,inc h.r,inc h.y,inc h.d,f⟩ r

lemma Good.map (g : P.Good) (φ : K →+* E) : (P.map φ).Good := by
  have n {x : K} (h : x≠0) : φ x≠0 := (map_ne_zero_iff φ φ.injective).mpr h
  constructor
  · constructor
    · simp only [Body.map,Function.comp_apply,g.sa,map_add]
    · simp only [Body.map,Function.comp_apply,g.sb,map_add]
    · intro i j h;simpa [Body.map,Body.det] using n (g.det i j h)
    · intro i j;simpa [Body.map,Body.dot] using n (g.dot i j)
    · intro i;exact n (g.nk i)
    · intro i;simpa [Body.map,q,ξ,η] using congrArg φ (g.sq i)
  · intro i;exact n (g.nr i)
  · intro i;simpa [Body.map,ξ] using n (g.nx i)
  · intro i;simpa [Body.map,η] using n (g.ny i)
  · intro i;simpa [Body.map,Jξ] using n (g.jx i)
  · intro i;simpa [Body.map,Jη] using n (g.jy i)
  · simpa [Body.map,inertia] using n g.ni
  · exact n g.xx
  · exact n g.dd
  · simpa [Body.map,q] using φ.injective.ne g.diff

end Body
end
end Three.ZPlane
