import IsoDegreesInjection

/-! Algebraic independence of the two actual distances. -/
namespace Three.IsoDegrees
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


open ZPlane

def read (t : Edge) (r : Snapshot) : UV ℝ →+* ℝ :=
  UV.atPair (RingHom.id ℝ) (RealPhase.dist r.1.pair (Axial.left t)) (RealPhase.dist r.1.pair t)

def Full (t : Edge) (S : Set Snapshot) :=
  ∀ p : UV ℝ, (∀ r∈S, read t r p=0) → p=0

def recorded (t : Edge) : UV ℝ →+* Phase :=
  UV.atPair sc (rootVar (Axial.left t)) (rootVar t)

lemma field (φ : Phase →+* E) (t : Edge) :
    φ.comp (recorded t)=UV.atPair (φ.comp sc) (side φ t) (IsoSample.base φ t) := by
  apply UV.ext
  · intro a
    rw [RingHom.comp_apply,recorded,UV.at_c,UV.at_c]
    rfl
  · rw [RingHom.comp_apply,recorded,UV.at_u,UV.at_u]
  rw [RingHom.comp_apply,recorded,UV.at_v,UV.at_v]

lemma measured (v : m.Valid r) (t) :
    (observe (relative r)).comp (recorded t)=read t r := by
  rw [field,read,side,IsoSample.base,Jacobi.root_value v,Jacobi.root_value v]
  have eq : (observe (relative r)).comp sc=RingHom.id ℝ:=RingHom.ext fun a=>read_scalar v a
  rw [eq]

theorem lengths (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (a : Match m t S)
    (b : ¬algebraicRates S) : Full t S := by
  obtain ⟨U,k,_⟩:=Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U):=⟨s,k⟩
  intro f y
  apply independent (freedom w u a n b)
  rw [map_zero,←field,RingHom.comp_apply,w.vanishes]
  rintro _ ⟨r,i,rfl⟩
  rw [←RingHom.comp_apply,measured (w.valid r i)]
  exact y r i

end
end Three.IsoDegrees
