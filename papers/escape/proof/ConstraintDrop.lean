import FrameAxis

/-! At height at most five with a position equation, the angular
conditions plus any further independent velocity equation would
exhaust the permissible prime inclusions before discarding energy. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open Symmetry MvPolynomial

variable {P : Ideal Phase} {m : Data} {h : ℝ} {ℓ : V ℝ}

structure Low (m : Data) (h : ℝ) (ℓ : V ℝ) (P : Ideal Phase) : Prop where
  prime : P.IsPrime
  height : P.height≤5
  joint : m.joint h ℓ≤P
  proper : ¬Horizontal P

lemma core_once {D : Phase → Phase} (d : Law D) {f} (a : f∈P)
    (b : D f∈P) (c : D (D f)=0) : f∈core d P := by
  intro n
  cases n with
  | zero => exact a
  | succ n => rw [Function.iterate_succ_apply];exact core_fixed d c b n

lemma barrier (k : Low m h ℓ P) {B} (b : B∈P) {D Z : Phase → Phase}
    (d : Law D) (z : Law Z) (df : ∀ c : domain, D (C c)=0)
    (zf : ∀ c : domain, Z (C c)=0)
    (db : D B∉P) (zb : Z B=0)
    (dl : ∀ i, D (m.errL ℓ i)∈P)
    (zl : ∀ i, Z (m.errL ℓ i)∈P)
    (dd : ∀ i, D (D (m.errL ℓ i))=0)
    (zd : ∀ i, Z (D (m.errL ℓ i))=0)
    (zz : ∀ i, Z (Z (m.errL ℓ i))=0) :
    Z (Z (m.H-sc h))∈P := by
  by_contra t
  obtain ⟨a,l⟩ := joint_le.mp k.joint
  have r : core z P<P := by
    by_cases u : Z (m.H-sc h)∈P
    · exact proper_core z u t
    exact proper_core z a u
  have u := core_prime sc z k.prime
  have w : core d (core z P)<core z P :=
    proper_core d (core_fixed z zb b) (fun g => db (r.le g))
  have v := core_prime sc d u
  have t₁ := rank_step k.prime u r (n:=4) (by norm_num;exact k.height)
  have t₂ := rank_step u v w (n:=3) (by norm_num;exact t₁)
  have e : ∀ i, m.errL ℓ i∈core d (core z P) := fun i =>
    core_once d (core_once z (l i) (zl i) (zz i)) (core_fixed z (zd i) (dl i)) (dd i)
  apply k.proper
  exact fun c n y => (angular_horizontal v t₂ e).2 c n (core_fixed d (df c) (core_fixed z (zf c) y))

def fixed (m : Data) (a : V Phase) :=
  ∀ x y, m.impulse x y ∘ a=0
lemma fixed_x : fixed m Xcol := fun x y => m.fixed_col x y _
lemma fixed_y : fixed m Ycol := fun x y => m.fixed_col x y _
lemma fixed_zero : fixed m 0 := fun x y => funext fun _ => (m.impulse_law x y).zero
lemma fixed_unit (i : Fin 3) : fixed m (unit i) := by
  intro x y
  funext j
  simp only [Function.comp_apply,unit,Pi.zero_apply]
  split <;> [exact (m.impulse_law x y).one;exact (m.impulse_law x y).zero]

variable {a b : V Phase}
lemma second_L (fa : fixed m a) (fb : fixed m b) (x y : V Phase) (i : Fin 3) :
    m.impulse x y (m.impulse a b (m.errL ℓ i))=0 := by
  have k := m.jShift a b ℓ
  have d := m.impulse_law x y
  have e : m.impulse x y ∘ (m.impulse a b ∘ m.errL ℓ)=0 := by
    rw [k,d.add3d,d.cross3d,d.cross3d,fa,fb,show m.impulse x y ∘ Xcol=0 from fixed_x _ _,
      show m.impulse x y ∘ Ycol=0 from fixed_y _ _]
    simp only [zero_cross,cross_zero,add_zero]
  exact congrFun e i

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 900000 in
lemma second_B (fa : fixed m a) (fb : fixed m b) (x y : V Phase)
    (q : Poly ℝ) : m.impulse x y (m.impulse a b (m.derivative (C (pos q))))=0 := by
  have u : ∀ i, m.impulse x y (m.impulse a b (velocity i))=0 := by
    have f := m.impulse_law x y
    have e (v : V Phase) (j : fixed m v) (i : Fin 3) : m.impulse x y (v i)=0 :=
      congrFun (j x y) i
    rintro (i|i)
    · change m.impulse x y ((m.impulse a b ∘ edgeV .x) i)=0
      rw [m.impulse_ve1,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        f.sub,prodD f,prodD f,c11,c12,m.impulse_const,m.impulse_const,e _ fa,e _ fb]
      ring
    · change m.impulse x y ((m.impulse a b ∘ edgeV .y) i)=0
      rw [m.impulse_ve2,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
        f.sub,prodD f,prodD f,c22,c12,m.impulse_const,m.impulse_const,e _ fb,e _ fa]
      ring
  have ko (v w) (r : domain) : m.impulse v w (C r)=0 := derivVec_C _ _
  induction q using MvPolynomial.induction_on with
  | C t =>
    rw [show m.derivative (C (pos (C t)))=0 from m.Dconst t,
      (m.impulse_law a b).zero,(m.impulse_law x y).zero]
  | add p q r s =>
    rw [map_add,map_add,m.law.add,(m.impulse_law a b).add,(m.impulse_law x y).add,r,s,zero_add]
  | mul_X p i r =>
    have k : m.derivative (C (pos (X i)))=velocity i := m.Dq i
    rw [map_mul,map_mul,prodD m.law,k]
    simp only [(m.impulse_law a b).add,prodD (m.impulse_law a b),
      (m.impulse_law x y).add,prodD (m.impulse_law x y),ko,r,u,
      mul_zero,zero_mul,add_zero,zero_add]

#print axioms barrier
end
end Three.RealPhase.Data.Restriction
