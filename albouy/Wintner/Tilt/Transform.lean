module

public import Tilt.Mirror
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Tilt.Unique
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A simultaneous spatial transformation and relabelling of two equal
masses preserves the equations and extends initial symmetry by uniqueness. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set
open scoped Matrix

variable {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ} {u : ℝ} {i j : Idx}

def linearMove (L : V ℝ) (b : Bool) : V ℝ →ₗ[ℝ] V ℝ where
  toFun := move L b
  map_add' x y := move_add L x y b
  map_smul' t x := move_smul L x b t

theorem move_length (L x : V ℝ) (b : Bool) : len (move L b x) = len x := by
  have h : mirror L x ⬝ᵥ mirror L x = x ⬝ᵥ x := by
    by_cases z : L = 0
    · simp [z,mirror]
    have g := (dot_pos z).ne'
    simp only [mirror,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      dotProduct_comm L x,smul_eq_mul]
    field_simp
    ring
  cases b <;> simp only [move,Bool.false_eq_true,ite_true,ite_false,len,
    neg_dotProduct,dotProduct_neg,neg_neg,h]

theorem move_inj (L : V ℝ) (b : Bool) : Function.Injective (move L b) := by
  intro x y h
  have e := move_length L (x-y) b
  rw [move_sub,h,sub_self] at e
  exact sub_eq_zero.mp (dot_eq_zero (by rw [← len_sq,← e,len_sq,zero_dotProduct]))

def transform (L : V ℝ) (b : Bool) (σ : Equiv.Perm Idx) (x : Q ℝ) : Q ℝ :=
  fun i => move L b (x (σ i))

theorem force_transform (M : System) (L : V ℝ) (b : Bool) (σ : Equiv.Perm Idx)
    (m : ∀ i, M.m (σ i) = M.m i) (x : Q ℝ) :
    transform L b σ (M.accel x) = M.accel (transform L b σ x) := by
  funext i
  change (linearMove L b) (M.accel x (σ i)) = _
  rw [System.accel,← Equiv.sum_comp σ, map_sum,System.accel]
  refine Finset.sum_congr rfl ?_
  intro j _
  have h : M.interaction (transform L b σ x) i j = M.interaction x (σ i) (σ j) := by
    simp only [System.interaction,transform,← move_sub,move_length]
  simp only [System.mass,m,h,transform,linearMove,LinearMap.coe_mk,AddHom.coe_mk,
    move_smul,move_sub]

theorem deriv_transform (L : V ℝ) (b : Bool) (σ : Equiv.Perm Idx) {x : Q ℝ}
    (d : HasDerivAt q x u) :
    HasDerivAt (fun t => transform L b σ (q t)) (transform L b σ x) u := by
  apply hasDerivAt_pi.mpr
  intro i
  exact (linearMove L b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
    (hasDerivAt_pi.mp d (σ i))

theorem Physical.transformed (p : Physical M I q v) (L : V ℝ) (b : Bool) (σ : Equiv.Perm Idx)
    (m : ∀ i, M.m (σ i) = M.m i) :
    Physical M I (fun t => transform L b σ (q t)) (fun t => transform L b σ (v t)) := by
  refine ⟨p.open_time,p.interval,?_,fun t h => deriv_transform L b σ (p.first t h),?_⟩
  · intro t ht i j n e
    exact p.apart t ht _ _ (σ.injective.ne n) (move_inj L b e)
  · intro t h
    rw [← force_transform M L b σ m]
    exact deriv_transform L b σ (p.second t h)

theorem sym_iff {L : V ℝ} {b : Bool} {x : Q ℝ} :
    Sym L b i j x ↔ transform L b (Equiv.swap i j) x = x := by
  constructor
  · intro a
    funext k
    rw [transform,a,Equiv.swap_apply_self]
  · intro a k
    have h := congrFun a (Equiv.swap i j k)
    rw [transform,Equiv.swap_apply_self] at h
    exact h

theorem Physical.propagate (p : Physical M I q v) (hu : u ∈ I) {L : V ℝ} {b : Bool}
    (m : M.m i = M.m j) (a : Sym L b i j (q u)) (c : Sym L b i j (v u)) :
    ∀ t ∈ I, Sym L b i j (q t) ∧ Sym L b i j (v t) := by
  have g (k) : M.m (Equiv.swap i j k) = M.m k := by
    rcases eq_or_ne k i with rfl|ki
    · rw [Equiv.swap_apply_left,m]
    rcases eq_or_ne k j with rfl|kj
    · rw [Equiv.swap_apply_right,m]
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  have r := (p.transformed L b (Equiv.swap i j) g).unique p hu (sym_iff.mp a) (sym_iff.mp c)
  exact fun t h => ⟨sym_iff.mpr (r t h).1,sym_iff.mpr (r t h).2⟩

end Tilt
