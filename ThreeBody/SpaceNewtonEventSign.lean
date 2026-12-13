module

public import ThreeBody.SpaceNewtonEventProducts
public import ThreeBody.SpaceLocalRead

/-! # Testing derivative signs on an entire interval or at a rational instant -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

def floorZ (b : Track) (f : Coeff) : ℚ := (low f:ℚ) / b.scale^2

def probeZ (b : Track) (f : Coeff) (r : ℚ) : ℚ := ratEval f r / b.scale^2

lemma floorZ_ok (b : Track) (f : Coeff) (hx : x ∈ Icc (0:ℝ) 1) :
    (floorZ b f:ℝ) ≤ ev f x / (b.scale:ℝ)^2 := by
  simp only [floorZ,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_pow]
  exact div_le_div_of_nonneg_right (low_ok f hx) (sq_nonneg _)

lemma probeZ_ok (b : Track) (f : Coeff) (r : ℚ) :
    (probeZ b f r:ℝ) = ev f r / (b.scale:ℝ)^2 := by
  rw [probeZ,Rat.cast_div,cast_eval,Rat.cast_pow,Rat.cast_natCast]

def LocalVisit (U : ℝ → E) (x : ℝ) : Prop := ‖U x‖ < 3/5 ∧ IsLocalMin (fun z => ‖U z‖) x

lemma visit_iff (F : ℝ → Triple3) (i : Pair) (t x : ℝ) (hh : h ≠ 0) :
    LocalVisit (approach F i t h) x ↔ Visit F i (t+h*x) :=
  and_congr Iff.rfl (shift_min (f := distance F i) (t := t) hh)

def rising (b : Track) := decide (b.slopeError < floorZ b b.curvatureZ)
def posTest (b : Track) (r : ℚ) := decide (b.productError < probeZ b b.prodZ r)
def negTest (b : Track) (r : ℚ) := decide (probeZ b b.prodZ r < -b.productError)

variable (hC : Tracking b U V₀ A₀)
include hC

lemma Tracking.ascends (hs : rising b = true) :
    StrictMonoOn (radialPair U V₀) (Icc (0:ℝ) 1) := by
  apply hC.toPairLaw.rising
  intro x hx
  have he : (b.slopeError:ℝ) < floorZ b b.curvatureZ := by
    exact_mod_cast of_decide_eq_true hs
  linarith only [he.trans_le (floorZ_ok _ _ hx),(abs_le.mp (hC.slope hx)).1]

lemma Tracking.pos_at (hx : (r:ℝ) ∈ Icc (0:ℝ) 1) (ht : posTest b r = true) :
    0 < radialPair U V₀ r := by
  have he : (b.productError:ℝ) < probeZ b b.prodZ r := by
    exact_mod_cast of_decide_eq_true ht
  rw [probeZ_ok] at he
  linarith only [he,(abs_le.mp (hC.product hx)).1]

lemma Tracking.neg_at (hx : (r:ℝ) ∈ Icc (0:ℝ) 1) (ht : negTest b r = true) :
    radialPair U V₀ r < 0 := by
  have he : (probeZ b b.prodZ r:ℝ) < -b.productError := by
    exact_mod_cast of_decide_eq_true ht
  rw [probeZ_ok] at he
  linarith only [he,(abs_le.mp (hC.product hx)).2]

lemma Tracking.far (hx : x ∈ Icc (0:ℝ) 1)
    (hf : ((b.scale:ℚ)*(3/5+b.dq))^2 ≤ (low (squareZ b.q):ℚ)) :
    3/5 ≤ ‖U x‖ := by
  have he : ((b.scale:ℝ)*(3/5+b.dq))^2 ≤ (low (squareZ b.q):ℝ) := by
    have ha := (Rat.cast_le (K := ℝ)).mpr hf
    push_cast at ha
    exact ha
  have hn : 3/5+(b.dq:ℝ) ≤ ‖fitted b.scale b.q x‖ := lower_square hC.positive he hx
  have hb := norm_le_norm_sub_add (fitted b.scale b.q x) (U x)
  rw [norm_sub_rev] at hb
  linarith only [hn,hb,hC.pos x hx]

end Newton

end ThreeBody.Space
