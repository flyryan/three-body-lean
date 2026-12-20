import HodographFinal

/-! Read the first directed separation, its velocity and its normalized direction in phase coordinates. -/
namespace Three.LineKepler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Umbilic Ruler Axial LineShape
variable {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {h t k : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot}


def X : V Phase := x position
def U : V Phase := x velocity
def R := rootVar .x
def N := invVar .x • X
def H := X ×₃ U
def E₂ (k : ℝ) := U ⋆₃ U-2*sc k*invVar .x
def A (k : ℝ) := U ×₃ H - sc k • N

def radius (r : Snapshot) := len (x r.1.pair)
def bearing (r : Snapshot) := (radius r)⁻¹ • x r.1.pair
def moment (r : Snapshot) := x r.1.pair ×₃ x r.2.pair
def energy (k : ℝ) (r : Snapshot) :=
  Hodograph.energy k (radius r) (x r.2.pair)
def eccentric (k : ℝ) (r : Snapshot) :=
  Hodograph.eccentric k (bearing r) (x r.2.pair) (moment r)

lemma read_X (a : m.Valid r) : observe (relative r) ∘ X=x r.1.pair :=
  funext fun i => congrFun (read_q a) (.inl i)

lemma read_U (a : m.Valid r) : observe (relative r) ∘ U=x r.2.pair :=
  funext fun i => congrFun (read_v a) (.inl i)

lemma read_R (a : m.Valid r) : observe (relative r) R=radius r := by
  rw [R,Jacobi.root_value a,r.1.dist_x]
  rfl

lemma read_N (a : m.Valid r) : observe (relative r) ∘ N=bearing r := by
  rw [N,smap,Fibre.inverse,read_X a,←show R=rootVar .x from rfl,read_R a,bearing]

lemma read_H (a : m.Valid r) : observe (relative r) ∘ H=moment r := by
  rw [H,map_cross,read_X a,read_U a,moment]

lemma size_ne (φ : Phase →+* E) : φ R≠0 := Place.radius φ .x

lemma radius_ne (a : m.Valid r) : radius r≠0 := by rw [←read_R a];exact size_ne _

end
end Three.LineKepler
