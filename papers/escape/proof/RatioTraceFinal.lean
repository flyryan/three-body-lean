import RatioTraceKernel

/-! Straightness on a prime family or an individual ordinary arc. -/
namespace Three.RatioTrace
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


open Symmetry

theorem prime (b : ∀ r∈S,m.Valid r) (q : (equationsOf S).IsPrime)
    (d : m.Invariant (equationsOf S)) (h : 0<a) (n : a≠1)
    (g : ∀ r∈S,shape t a r) (j : ∀ r∈S,flat r) : Ruler.Straight S := by
  obtain ⟨U,k,_⟩:=Jacobi.generic (W:=relative '' S) q
  let φ:=germAt U
  change RingHom.ker φ=equationsOf S at k
  have w (x) : φ x=0 ↔ x∈equationsOf S := by rw [←RingHom.mem_ker,k]
  have p : Rule φ (φ ∘ m.derivative):=m.law.post φ
  obtain ⟨F,f,l⟩:=(descend p (fun x v=>(w _).mpr (d x ((w _).mp v)))).total
  have u : ∀ x,F (φ x)=φ (m.derivative x):=fun x=>l _ _ ⟨x,rfl,rfl⟩
  have r : 0<φ (sc a):=Jacobi.positive (φ.comp sc) h
  have e : φ (sc a)≠1:= by
    intro h₁
    apply n
    apply (φ.comp sc).injective
    rw [map_one]
    exact h₁
  have z:=lift b k j t
  exact down b k ((realize f u t).straight (RatioVertex.positive _ _ _) (RatioVertex.positive _ _ _)
    (RatioVertex.positive _ _ _) r e (RatioVertex.fixed u a) (RatioTrace.scale b k g) z.1 z.2)

theorem preserved (b : S⊆m.shell h ℓ) (q : (cartEquations S).IsPrime) (d : m.Persists S)
    (ha : 0<a) (n : a≠1) (g : ∀ r∈S,shape t a r) (j : ∀ r∈S,flat r) :
    Ruler.Straight S :=
  prime (fun _ i=>(b i).1) ((same_prime b).mp q) (invariant_set (fun _ i=>(b i).1) d) ha n g j

theorem ordinary (c : m.CartesianMotion I p v) (u : s∈I)
    (ha : 0<a) (n : a≠1) (g : ∀ t'∈I,shape t a (p t',v t'))
    (j : ∀ t'∈I,flat (p t',v t')) : ∀ t'∈I,area (p t',v t')=0 := by
  have x : (equationsOf (arc I p v)).IsPrime:=by rw [exact_ideal c u];exact Trace.prime _ _
  have k:=prime (Trace.valid c) x (stable c) ha n (t:=t)
    (by rintro _ ⟨l,e,rfl⟩;exact g l e)
    (by rintro _ ⟨l,e,rfl⟩;exact j l e)
  exact fun _ i=>k _ (holds i)

end
end Three.RatioTrace
