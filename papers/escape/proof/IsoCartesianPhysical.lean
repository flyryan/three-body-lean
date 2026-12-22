import IsoCartesianDecision

/-! Descend a prime invariant ideal to a field and return the two alternatives to every physical state. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


def equalAt (t : Edge) (r : Snapshot) :=
  RealPhase.dist r.1.pair (Axial.left t)=RealPhase.dist r.1.pair (Axial.right t)

def pairs (t : Edge) (S : Set Snapshot) := ∀ r∈S, equalAt t r

def mirror (m : Data) (t : Edge) (S : Set Snapshot) :=
  twin m t=Jacobi.opposite m (Axial.right t) ∧ ∀ r∈S,IsoJets.orthogonal t r

lemma read (z : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S) (e j : Edge) :
    φ (rootVar e)=φ (rootVar j) ↔
      ∀ r∈S,RealPhase.dist r.1.pair e=RealPhase.dist r.1.pair j := by
  rw [←sub_eq_zero,←map_sub,←RingHom.mem_ker,k]
  constructor
  · intro d r i
    have y:=d _ (Set.mem_image_of_mem relative i)
    rwa [map_sub,Jacobi.root_value (z r i),Jacobi.root_value (z r i),sub_eq_zero] at y
  rintro d _ ⟨r,i,rfl⟩
  rw [map_sub,Jacobi.root_value (z r i),Jacobi.root_value (z r i),d r i,sub_self]

lemma physical (z : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (w : IsoJets.Four t φ) : ∀ r∈S,IsoJets.orthogonal t r := by
  intro r i
  have d {x} (y : φ x=0) : observe (relative r) x=0 := by
    rw [←RingHom.mem_ker,k] at y
    exact y _ (Set.mem_image_of_mem relative i)
  exact (IsoJets.reading (z r i) t).mp ⟨d w.xy,d w.uy,d w.xv,d w.uv⟩

open Symmetry

theorem necessary (z : ∀ r∈S,m.Valid r) (p : (equationsOf S).IsPrime)
    (u : m.Invariant (equationsOf S)) (a : pairs t S) : IsoSample.Equal S ∨ mirror m t S := by
  obtain ⟨U,k,_⟩:=Jacobi.generic (W:=relative '' S) p
  let φ:=germAt U
  change RingHom.ker φ=equationsOf S at k
  have b : Rule φ (φ ∘ m.derivative):=m.law.post φ
  have w (x) : φ x=0 ↔ x∈equationsOf S := by rw [←RingHom.mem_ker,k]
  obtain ⟨F,f,l⟩:= (descend b (fun x v=>(w _).mpr (u x ((w _).mp v)))).total
  have q : ∀ x,F (φ x)=φ (m.derivative x) := fun x=>l _ _ ⟨x,rfl,rfl⟩
  have i : sameSide φ t := (read z k _ _).mpr a
  rcases branch (Jacobi.germ_roots U) f q i with y|⟨d,e⟩
  · exact .inl fun r j=>all_lengths t ((read z k t (Axial.left t)).mp y _ j) (a r j)
  exact .inr ⟨d,physical z k e⟩

theorem family (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (a : pairs t S) : IsoSample.Equal S ∨ mirror m t S :=
  necessary (fun _ i=>(s i).1) ((same_prime s).mp p)
    (invariant_set (fun _ i=>(s i).1) u) a

end
end Three.IsoCartesian
