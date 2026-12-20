import LineKeplerCoordinates

/-! A generic Euler point satisfies the radial and rotating Kepler equations on the first edge. -/
namespace Three.LineKepler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


def radialForce (k : ℝ) : V Phase := (-sc k * invVar .x^3) • X

lemma force_read (a : m.Valid r) (u : Alike m r t) :
    observe (relative r) ∘ (m.derivative ∘ U)=observe (relative r) ∘ radialForce (μ m t) := by
  have d : observe (relative r) ∘ (m.derivative ∘ U)=x (m.acceleration r.1).pair :=
    funext fun i => congrFun (read_a a) (.inl i)
  rw [d,u.acceleration,radialForce,smap,map_mul,map_neg,map_pow,Fibre.inverse,
    read_scalar a,read_X a,←show R=rootVar .x from rfl,read_R a,inv_pow,←div_eq_mul_inv]
  rfl

lemma force_eval (w : Ruler.At m h ℓ S φ) (u : ∀ r∈S, Alike m r t) :
    φ ∘ (m.derivative ∘ U)=φ ∘ radialForce (μ m t) := by
  funext i
  change φ (m.derivative (U i))=φ (radialForce (μ m t) i)
  rw [←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨r,a,rfl⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (force_read (w.valid r a) (u r a)) i)

theorem dynamics (w : Ruler.At m h ℓ S φ) (b : central m t) (u : ∀ r∈S, Alike m r t)
    (d : Law D) (f : ∀ z, D (φ z)=φ (m.derivative z)) :
    Hodograph.Motion D (φ (sc (μ m t))) (φ R) (φ ∘ N) (φ ∘ U) (φ ∘ H) := by
  refine ⟨d,by rw [f,m.dsc,map_zero],(map_ne_zero (φ.comp sc)).mpr b.attractive.ne',
    size_ne φ,normalized φ,?_,?_,?_⟩
  · rw [original,H,map_cross]
  · rw [original]
    funext i
    change D (φ (position (.inl i)))=φ (velocity (.inl i))
    rw [f,position,m.Dq];rfl
  have g : D ∘ φ ∘ U=φ ∘ (m.derivative ∘ U) := funext fun _ => f _
  rw [g,force_eval w u,radialForce,smap,map_mul,map_neg,map_pow,Fibre.inverse,←original φ,
    smul_smul]
  congr 1
  unfold R
  have z := Place.radius φ .x
  field_simp

end
end Three.LineKepler
