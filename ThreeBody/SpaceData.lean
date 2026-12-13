module

public import ThreeBody.TotalApproach

/-! # The raw three-edge spatial lift and the common momentum shift -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev U := EuclideanSpace ℝ (Fin 4)

/-- The first triple is the three roots for oriented edges 12, 23, 31.
The second triple is their canonical momenta. -/
abbrev Phase := Bodies U × Bodies U

def L (u v : U) : E := !₂[
  u 2 * v 0 + u 3 * v 1 + u 0 * v 2 + u 1 * v 3,
  -u 3 * v 0 + u 2 * v 1 + u 1 * v 2 - u 0 * v 3,
  u 0 * v 0 + u 1 * v 1 - u 2 * v 2 - u 3 * v 3]

def Lt (u : U) (x : E) : U := !₂[
  u 2 * x 0 - u 3 * x 1 + u 0 * x 2,
  u 3 * x 0 + u 2 * x 1 + u 1 * x 2,
  u 0 * x 0 + u 1 * x 1 - u 2 * x 2,
  u 1 * x 0 - u 0 * x 1 - u 3 * x 2]

def J (u : U) : U := !₂[-u 1,u 0,-u 3,u 2]
def Q (u : U) : E := L u u
def B (u w : U) : E := (1/2:ℝ) • L u w
def P (u w : U) : E := (‖u‖^2)⁻¹ • B u w

def r₁ (p : Phase) : ℝ := ‖p.1.1‖^2
def b₁ (p : Phase) : E := B p.1.1 p.2.1
def P₁ (p : Phase) : E := P p.1.1 p.2.1
def α₁ (M : Masses) : ℝ := M.m₁⁻¹ + M.m₂⁻¹
def c₁ (M : Masses) : ℝ := M.G * M.m₁ * M.m₂
def d₁ (M : Masses) (p : Phase) := α₁ M * ‖p.2.1‖^2 / 8 - c₁ M

def r₂ (p : Phase) : ℝ := ‖p.1.2.1‖^2
def b₂ (p : Phase) : E := B p.1.2.1 p.2.2.1
def P₂ (p : Phase) : E := P p.1.2.1 p.2.2.1
def α₂ (M : Masses) : ℝ := M.m₂⁻¹ + M.m₃⁻¹
def c₂ (M : Masses) : ℝ := M.G * M.m₂ * M.m₃
def d₂ (M : Masses) (p : Phase) := α₂ M * ‖p.2.2.1‖^2 / 8 - c₂ M

def r₃ (p : Phase) : ℝ := ‖p.1.2.2‖^2
def b₃ (p : Phase) : E := B p.1.2.2 p.2.2.2
def P₃ (p : Phase) : E := P p.1.2.2 p.2.2.2
def α₃ (M : Masses) : ℝ := M.m₃⁻¹ + M.m₁⁻¹
def c₃ (M : Masses) : ℝ := M.G * M.m₃ * M.m₁
def d₃ (M : Masses) (p : Phase) := α₃ M * ‖p.2.2.2‖^2 / 8 - c₃ M

def R (p : Phase) := r₁ p + r₂ p + r₃ p
def vol (p : Phase) := r₁ p * r₂ p * r₃ p

def closure (p : Phase) := Q p.1.1 + Q p.1.2.1 + Q p.1.2.2
def gauge (p : Phase) := b₁ p + b₂ p + b₃ p
def fiber (p : Phase) : Bodies ℝ :=
  (⟪J p.1.1,p.2.1⟫, ⟪J p.1.2.1,p.2.2.1⟫, ⟪J p.1.2.2,p.2.2.2⟫)

/-- The energy constraint, regular even when a single edge vanishes. -/
def K (M : Masses) (e : ℝ) (p : Phase) : ℝ :=
  r₂ p * r₃ p * d₁ M p + r₃ p * r₁ p * d₂ M p + r₁ p * r₂ p * d₃ M p -
    M.m₂⁻¹ * r₃ p * ⟪b₁ p,b₂ p⟫ - M.m₃⁻¹ * r₁ p * ⟪b₂ p,b₃ p⟫ -
    M.m₁⁻¹ * r₂ p * ⟪b₃ p,b₁ p⟫ - e * vol p

structure Valid (M : Masses) (e : ℝ) (p : Phase) : Prop where
  energy : K M e p = 0
  closed : closure p = 0
  horizontal : fiber p = 0
  balanced : gauge p = 0

def centered (M : Masses) (q : Bodies E) : Bodies E :=
  q - (M.center q,M.center q,M.center q)

def pos (M : Masses) (p : Phase) : Bodies E :=
  centered M (0, Q p.1.1, -Q p.1.2.2)

def fromP (M : Masses) (x y z : E) : Bodies E :=
  (M.m₁⁻¹ • (z-x), M.m₂⁻¹ • (x-y), M.m₃⁻¹ • (y-z))

def vel (M : Masses) (p : Phase) : Bodies E := fromP M (P₁ p) (P₂ p) (P₃ p)

/-- The canonical field before the momentum shift, one edge at a time.
Here D is the derivative of K in b, A its derivative in r, and h the
diagonal mass coefficient times the two other radii. -/
def X (h : ℝ) (D : E) (u w : U) := (h/4) • w + (1/2:ℝ) • Lt u D
def Y (A : ℝ) (D : E) (u w : U) := (-2*A) • u - (1/2:ℝ) • Lt w D
def db (u w x y : U) := B x w + B u y

def D₁ (M : Masses) (p : Phase) :=
  (-M.m₂⁻¹ * r₃ p) • b₂ p + (-M.m₁⁻¹ * r₂ p) • b₃ p
def A₁ (M : Masses) (e : ℝ) (p : Phase) :=
  r₃ p * d₂ M p + r₂ p * d₃ M p - M.m₃⁻¹ * ⟪b₂ p,b₃ p⟫ - e * r₂ p * r₃ p
def X₁ (M : Masses) (p : Phase) :=
  X (α₁ M * r₂ p * r₃ p) (D₁ M p) p.1.1 p.2.1
def Y₁ (M : Masses) (e : ℝ) (p : Phase) :=
  Y (A₁ M e p) (D₁ M p) p.1.1 p.2.1

def D₂ (M : Masses) (p : Phase) :=
  (-M.m₃⁻¹ * r₁ p) • b₃ p + (-M.m₂⁻¹ * r₃ p) • b₁ p
def A₂ (M : Masses) (e : ℝ) (p : Phase) :=
  r₁ p * d₃ M p + r₃ p * d₁ M p - M.m₁⁻¹ * ⟪b₃ p,b₁ p⟫ - e * r₃ p * r₁ p
def X₂ (M : Masses) (p : Phase) :=
  X (α₂ M * r₃ p * r₁ p) (D₂ M p) p.1.2.1 p.2.2.1
def Y₂ (M : Masses) (e : ℝ) (p : Phase) :=
  Y (A₂ M e p) (D₂ M p) p.1.2.1 p.2.2.1

def D₃ (M : Masses) (p : Phase) :=
  (-M.m₁⁻¹ * r₂ p) • b₁ p + (-M.m₃⁻¹ * r₁ p) • b₂ p
def A₃ (M : Masses) (e : ℝ) (p : Phase) :=
  r₂ p * d₁ M p + r₁ p * d₂ M p - M.m₂⁻¹ * ⟪b₁ p,b₂ p⟫ - e * r₁ p * r₂ p
def X₃ (M : Masses) (p : Phase) :=
  X (α₃ M * r₁ p * r₂ p) (D₃ M p) p.1.2.2 p.2.2.2
def Y₃ (M : Masses) (e : ℝ) (p : Phase) :=
  Y (A₃ M e p) (D₃ M p) p.1.2.2 p.2.2.2

def delta (M : Masses) (e : ℝ) (p : Phase) : E :=
  (R p)⁻¹ • (db p.1.1 p.2.1 (X₁ M p) (Y₁ M e p) +
    db p.1.2.1 p.2.2.1 (X₂ M p) (Y₂ M e p) +
    db p.1.2.2 p.2.2.2 (X₃ M p) (Y₃ M e p))

def field (M : Masses) (e : ℝ) (p : Phase) : Phase :=
  ((X₁ M p,X₂ M p,X₃ M p),
   Y₁ M e p - (2:ℝ) • Lt p.1.1 (delta M e p),
   Y₂ M e p - (2:ℝ) • Lt p.1.2.1 (delta M e p),
   Y₃ M e p - (2:ℝ) • Lt p.1.2.2 (delta M e p))

lemma R_nonneg (p : Phase) : 0 ≤ R p := by
  unfold R r₁ r₂ r₃
  positivity

lemma vol_nonneg (p : Phase) : 0 ≤ vol p := by
  unfold vol r₁ r₂ r₃
  positivity

lemma R_continuous : Continuous R := by
  unfold R r₁ r₂ r₃
  fun_prop

lemma vol_continuous : Continuous vol := by
  unfold vol r₁ r₂ r₃
  fun_prop

end ThreeBody.Space
