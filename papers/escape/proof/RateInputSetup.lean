import BoundaryAllFinal

/-! Six relative velocities and three square roots of inverse distances. -/
namespace Three.RateInput
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology 
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


abbrev Vars := Idx ⊕ Edge
abbrev Test := MvPolynomial Vars R

def rate (i : Idx) : Test := X (.inl i)

def lift (x : Vars → ℝ) : Point := x ∘ Sum.inl
def scale (x : Vars → ℝ) (e : Edge) : ℝ := x (.inr e)^2

def read (q : Triple) (x : Vars → ℝ) := eval₂Hom (eval q.pair) x

lemma rate_read (q : Triple) (x : Vars → ℝ) (i : Idx) :
    read q x (rate i)=lift x i := eval₂Hom_X' _ _ _

def distance (e : Edge) : Test := X (.inr e)^4 * C (RealPhase.square e)-1

lemma distance_read (q : Triple) (x : Vars → ℝ) (e : Edge) :
    read q x (distance e)=0 ↔ scale x e * RealPhase.dist q.pair e = 1 := by
  rw [distance,read,map_sub,map_mul,map_pow,eval₂Hom_X',eval₂Hom_C,
    ←RealPhase.dist_sq,map_one,sub_eq_zero]
  let y := scale x e * RealPhase.dist q.pair e
  have h : 0≤y := mul_nonneg (_root_.sq_nonneg _) (Real.sqrt_nonneg _)
  rw [show x (.inr e)^4*(RealPhase.dist q.pair e*RealPhase.dist q.pair e)=y^2 by
    dsimp [y,scale];ring]
  change y^2=1 ↔ y=1
  constructor
  · intro j
    nlinarith
  intro j
  rw [j,one_pow]

def correct (q : Triple) (x : Vars → ℝ) :=
  ∀ e, read q x (distance e)=0

lemma scales {x : Vars → ℝ} (e : correct q x) (j : Edge) :
    scale x j=(RealPhase.dist q.pair j)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((distance_read q x j).mp (e j))

lemma apart {x : Vars → ℝ} (e : correct q x) : q.apart := by
  apply q.admissible.mp
  intro j h
  have z := (distance_read q x j).mp (e j)
  rw [h,mul_zero] at z
  exact zero_ne_one z

def extend (q v : Triple) : Vars → ℝ :=
  Sum.elim v.pair fun e=>Real.sqrt ((RealPhase.dist q.pair e)⁻¹)

lemma extension (a : q.apart) (v : Triple) :
    correct q (extend q v) ∧ lift (extend q v)=v.pair := by
  refine ⟨fun e=>?_,rfl⟩
  rw [distance_read]
  change (Real.sqrt ((RealPhase.dist q.pair e)⁻¹))^2 * _=_
  have t : 0 ≤ RealPhase.dist q.pair e := Real.sqrt_nonneg _
  rw [Real.sq_sqrt (inv_nonneg.mpr t),inv_mul_cancel₀ (q.admissible.mpr a e)]

end
end Three.RateInput
