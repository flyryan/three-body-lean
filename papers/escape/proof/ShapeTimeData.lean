import ShapeOrderFinal

/-! An equation on squared distances and constant quotients on a motion. -/
namespace Three.ShapeTime
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ} {i j : Edge}


def weighted (t : Edge) (b f : ℝ) (r : Snapshot) :=
  RealPhase.dist r.1.pair (Axial.right t)^2+b*RealPhase.dist r.1.pair t^2=
  f*RealPhase.dist r.1.pair (Axial.left t)^2

lemma lift_weighted (w : ∀ r∈S,m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (l : ∀ r∈S,weighted t b f r) :
    φ (rootVar (Axial.right t))^2+φ (sc b)*φ (rootVar t)^2=
    φ (sc f)*φ (rootVar (Axial.left t))^2 := by
  rw [←sub_eq_zero,←map_pow,←map_pow,←map_pow,←map_mul,←map_mul,←map_add,
    ←map_sub,←RingHom.mem_ker,k]
  rintro _ ⟨p,i,rfl⟩
  simp only [map_sub,map_add,map_mul,map_pow,read_scalar (w p i),
    Jacobi.root_value (w p i),sub_eq_zero]
  exact l p i

lemma constant_ratio (c : m.CartesianMotion I p v) (u : s∈I)
    (k : RingHom.ker φ=equationsOf (arc I p v))
    (g : ∀ x,D (φ x)=φ (m.derivative x))
    (z : D (φ (rootVar i)/φ (rootVar j))=0) :
    ∀ t'∈I, RealPhase.dist (p t').pair i =
      RealPhase.dist (p s).pair i/RealPhase.dist (p s).pair j * RealPhase.dist (p t').pair j := by
  let q := rootVar i*invVar j
  have e : m.derivative q∈equationsOf (arc I p v) := by
    rw [←k,RingHom.mem_ker,←g,show q=rootVar i*invVar j from rfl,map_mul,
      Fibre.inverse,←div_eq_mul_inv]
    exact z
  let f : ℝ → ℝ := fun t=>observe (relative (p t,v t)) q
  have d (x) (hx : x∈I) : HasDerivAt f 0 x := by
    rw [←on_arc.mp e x hx]
    exact c.project.chain hx q
  have read (x) (hx : x∈I) : f x=RealPhase.dist (p x).pair i/RealPhase.dist (p x).pair j := by
    have a:=Trace.valid c _ (holds hx)
    dsimp only [f,q]
    rw [map_mul,Fibre.inverse,Jacobi.root_value a,Jacobi.root_value a,div_eq_mul_inv]
  intro x hx
  have h : f x=f s:=c.op.is_const_of_deriv_eq_zero c.interval
    (fun y hy=>(d y hy).differentiableAt.differentiableWithinAt)
    (fun {_} hy=>(d _ hy).deriv) hx u
  rw [read _ hx,read _ u] at h
  exact (div_eq_iff ((p x).admissible.mpr (c.apart _ hx) j)).mp h

end
end Three.ShapeTime
