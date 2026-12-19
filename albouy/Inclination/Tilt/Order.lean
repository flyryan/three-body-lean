module

public import Tilt.Place
public import Mathlib.RingTheory.Derivation.Basic

/-! Leading-derivative rules. The order loss e is positive in the ramified case. -/
@[expose] public section
noncomputable section
namespace Tilt.Place

variable {F : Type} [Field F] {P : Place F} {n m : ℤ} {x y : F} {a b : P.k}

theorem At.neg0 (h : P.At x n 0) : P.At (-x) n 0 :=
  h.neg.change neg_zero

theorem At.add0 (h : P.At x n a) (g : P.At y n 0) : P.At (x+y) n a :=
  (h.add g).change (add_zero _)

theorem At.zeroAdd (h : P.At x n 0) (g : P.At y n b) : P.At (x+y) n b :=
  (h.add g).change (zero_add _)

theorem At.sub0 (h : P.At x n a) (g : P.At y n 0) : P.At (x-y) n a :=
  (h.sub g).change (sub_zero _)

theorem At.pow0 (h : P.At x 0 a) (j : ℕ) : P.At (x^j) 0 (a^j) :=
  (h.pow j).shift (zero_mul _)

theorem At.inv0 (h : P.At x 0 a) (ha : a ≠ 0) : P.At x⁻¹ 0 a⁻¹ :=
  (h.inv ha).shift neg_zero

theorem At.div0 (h : P.At x n a) (g : P.At y 0 b) (hb : b ≠ 0) : P.At (x/y) n (a/b) :=
  (h.div g hb).shift (sub_zero _)

theorem At.eq (h : P.At x n a) (g : P.At y n b) (he : x = y) : a = b :=
  h.unique (he.symm ▸ g)

theorem At.const (h : P.At x 0 a) (u : ℤ) : P.At ((u : F)*x) 0 (u*a) :=
  (P.int u).smul h

theorem At.two (h : P.At x n a) : P.At (2*x) n (2*a) := by
  simpa using (P.nat 2).smul h

theorem At.three (h : P.At x n a) : P.At (3*x) n (3*a) := by
  simpa using (P.nat 3).smul h

theorem At.six (h : P.At x n a) : P.At (6*x) n (6*a) := by
  simpa using (P.nat 6).smul h

theorem At.eight (h : P.At x n a) : P.At (8*x) n (8*a) := by
  simpa using (P.nat 8).smul h

theorem At.ne_of_lt (h : P.At x n a) (g : P.At y m b) (ha : a ≠ 0) (hlt : n < m) :
    x ≠ y := fun hxy => ha (h.eq (g.down hlt) hxy)

theorem At.addLater (h : P.At x n a) (g : P.At y m b) (hlt : n < m) :
    P.At (x+y) n a := h.add0 (g.down hlt)

theorem At.subLater (h : P.At x n a) (g : P.At y m b) (hlt : n < m) :
    P.At (x-y) n a := h.sub0 (g.down hlt)

theorem At.of_mul (h : P.At (x*y) n a) (g : P.At y m b) (hb : b ≠ 0) :
    P.At x (n-m) (a/b) := by
  simpa [g.nonzero hb] using h.div g hb

theorem At.of_div (h : P.At (x/y) n a) (g : P.At y m b) (hb : b ≠ 0) :
    P.At x (n+m) (a*b) := by
  simpa [g.nonzero hb] using h.mul g

theorem At.boundPow (h : P.At (x^2) 0 a) : ∃ b, P.At x 0 b ∧ b^2 = a := by
  rcases P.integral x with ⟨b,hb⟩|⟨n,b,hb,hn,hnz⟩
  · exact ⟨b,hb,(hb.pow0 2).unique h⟩
  · have g := h.le (hb.pow 2) (pow_ne_zero _ hnz)
    norm_num at g
    omega

theorem deep (P : Place F) (n : ℤ) : P.At (P.pi^n) n 1 :=
  ⟨1,by simp,by simp⟩

def Bound (P : Place F) (x : F) (n : ℤ) := ∃ a, P.At x n a

theorem At.bound (h : P.At x n a) : P.Bound x n := ⟨_,h⟩

theorem Bound.weaken (h : P.Bound x n) (hm : m ≤ n) : P.Bound x m := by
  obtain ⟨_,g⟩ := h
  rcases hm.eq_or_lt with rfl|hm
  · exact g.bound
  exact (g.down hm).bound

theorem Bound.down (h : P.Bound x n) (hm : m < n) : P.At x m 0 := by
  obtain ⟨_,g⟩ := h
  exact g.down hm

theorem Bound.add (h : P.Bound x n) (g : P.Bound y n) : P.Bound (x+y) n := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact (h.add g).bound

theorem Bound.sub (h : P.Bound x n) (g : P.Bound y n) : P.Bound (x-y) n := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact (h.sub g).bound

theorem Bound.mul (h : P.Bound x n) (g : P.Bound y m) : P.Bound (x*y) (n+m) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,g⟩ := g
  exact (h.mul g).bound

theorem Bound.smul (h : P.Bound x 0) (g : P.Bound y m) : P.Bound (x*y) m := by
  simpa using h.mul g

theorem Bound.mul0 (h : P.Bound x n) (g : P.Bound y 0) : P.Bound (x*y) n := by
  simpa using h.mul g

theorem Bound.mem (h : P.Bound x 0) : x ∈ P.O := by
  obtain ⟨_,h⟩ := h
  exact h.nonneg le_rfl

variable (P) (D : Derivation ℤ F F)

/-- A local vector field vanishing normally to the divisor. -/
structure Tangent : Prop where
  regular : ∀ {x}, x ∈ P.O → D x ∈ P.O
  stable : ∀ {x}, P.At x 0 0 → P.At (D x) 0 0

/-- A derivation transverse to the divisor, possibly with a pole. -/
structure Ram where
  e : ℤ
  u : P.k
  pos : 0 < e
  nz : u ≠ 0
  dpi : P.At (D P.pi) (1-e) u
  regular : ∀ {x}, x ∈ P.O → P.Bound (D x) (1-e)

variable {P D}

theorem Ram.d (s : P.Ram D) (h : P.At x n a) :
    P.At (D x) (n-s.e) ((n : P.k)*s.u*a) := by
  obtain ⟨v,rfl,rfl⟩ := h
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, D.leibniz_zpow, smul_eq_mul, zsmul_eq_mul]
  have h₀ := ((P.deep n).bound.mul (s.regular v.property)).down
    (m:=n-s.e) (by omega)
  have h₁ := (((P.int n).smul ((P.deep (n-1)).mul s.dpi)).shift
      (m:=n-s.e) (by omega))
  exact (h₀.zeroAdd ((P.basic v).smul h₁)).change (by ring)

theorem Ram.dd (s : P.Ram D) (h : P.At x n a) :
    P.At (D (D x)) (n-2*s.e) ((n : P.k)*(n-s.e)*s.u^2*a) := by
  exact ((s.d (s.d h)).shift (by omega)).change (by push_cast; ring)

theorem Ram.reg (s : P.Ram D) (h : P.At x 0 a) : P.At (D x) (-s.e) 0 := by
  simpa using s.d h

theorem Ram.reg2 (s : P.Ram D) (h : P.At x 0 a) : P.At (D (D x)) (-2*s.e) 0 := by
  simpa using s.dd h

end Tilt.Place
