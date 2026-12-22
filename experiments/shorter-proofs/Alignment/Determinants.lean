module

public import Alignment.Release

/-! # Three oriented sides and their Newtonian torques -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Scalene
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
end ThreeBody.Scalene

namespace ThreeBody.Release.Planar
open ThreeBody.Uniform Relabel
open Scalene (Plane)
variable {s t T σ : ℝ} {Q V : Bodies Plane} {M : Masses} {q v : ℝ → Bodies Plane}

/-- Both choices of orientation give the same squared area. -/
def det (σ : ℝ) (u w : Plane) := σ * (u 0 * w 1 - u 1 * w 0)
def S (σ : ℝ) (Q : Bodies Plane) := det σ (leftGap Q) (rightGap Q)
def D (σ : ℝ) (Q V : Bodies Plane) :=
  det σ (leftGap V) (rightGap Q) + det σ (leftGap Q) (rightGap V)

def A (Q : Bodies Plane) := -gap Q
def B (Q : Bodies Plane) := -gap (cycle Q)

/-- P, J, K are the signed angular momenta per unit reduced mass for
the edges 23, 31, 12 respectively. R is a mixed determinant. -/
def P (σ : ℝ) (Q V : Bodies Plane) := det σ (rightGap Q) (rightGap V)
def J (σ : ℝ) (Q V : Bodies Plane) := P σ (cycle Q) (cycle V)
def K (σ : ℝ) (Q V : Bodies Plane) := det σ (leftGap Q) (leftGap V)
def R (σ : ℝ) (Q V : Bodies Plane) := det σ (leftGap Q) (rightGap V)

lemma A_pos : 0 < A Q ↔ d12 Q < d13 Q := by simp [A,gap]
lemma B_pos : 0 < B Q ↔ d23 Q < d12 Q := by simp [B,gap_cycle]

lemma det_sq (h : σ^2 = 1) (x y : Plane) :
    det σ x y ^ 2 = ‖x‖^2 * ‖y‖^2 - ⟪x,y⟫^2 := by
  rw [det,mul_pow,h]
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

lemma square (h : σ^2 = 1) (Q V : Bodies Plane) : S σ Q ^ 2 = area (Q,V) :=
  det_sq h _ _

lemma oriented (h : σ^2 = 1) (hs : 0 < S σ Q) : triangle Q := by
  show 0 < area (Q,Q)
  rw [← square h]
  exact sq_pos_of_pos hs

lemma orientation (h : triangle Q) : ∃ σ : ℝ, σ^2 = 1 ∧ 0 < S σ Q := by
  have hsq : 0 < S 1 Q ^ 2 := by rw [square (by norm_num) Q Q]; exact h
  rcases lt_or_gt_of_ne (show S 1 Q ≠ 0 by intro he; rw [he] at hsq; norm_num at hsq) with hn|hp
  · exact ⟨-1,by norm_num,by simpa only [S,det,neg_mul,neg_pos] using hn⟩
  exact ⟨1,by norm_num,hp⟩

lemma S_cycle (σ : ℝ) (Q : Bodies Plane) : S σ (cycle Q) = S σ Q := by
  simp only [S,cycle,leftGap,rightGap,det,PiLp.sub_apply]
  ring

lemma D_cycle (σ : ℝ) (Q V : Bodies Plane) : D σ (cycle Q) (cycle V) = D σ Q V := by
  simp [D,cycle,leftGap,rightGap,det]
  ring

/-- The area and difference of squared lengths have a Wronskian linear in
the three signed angular momenta. No division at alignment is needed. -/
private lemma wronskian (σ : ℝ) (a c u w : Plane) :
    det σ c a * (2*(⟪c+a,w+u⟫-⟪c,w⟫)) -
      (det σ w a + det σ c u)*(‖c+a‖^2-‖c‖^2) =
      (‖c+a‖^2+‖c‖^2)*(-det σ a u) +
      ‖a‖^2*(det σ (-(c+a)) (-(w+u)) + det σ c w) := by
  simp only [← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ,det]
  norm_num
  ring

theorem first (σ : ℝ) (Q V : Bodies Plane) :
    S σ Q * (-rate Q V) - D σ Q V * A Q =
      (d13 Q+d12 Q)*(-P σ Q V) + d23 Q*(J σ Q V+K σ Q V) := by
  have he := wronskian σ (rightGap Q) (leftGap Q) (rightGap V) (leftGap V)
  rw [gap_sum,gap_sum,neg_sub,neg_sub] at he
  unfold A gap rate Round.r12 Round.r13 d13 d12 d23
  rw [← mul_neg,neg_sub,neg_sub]
  exact he

theorem second (σ : ℝ) (Q V : Bodies Plane) :
    S σ Q * (-rate (cycle Q) (cycle V)) - D σ Q V * B Q =
      (d12 Q+d23 Q)*(-J σ Q V) + d13 Q*(K σ Q V+P σ Q V) := by
  have he := first σ (cycle Q) (cycle V)
  rw [S_cycle,D_cycle,(cycle_sides Q).2.2,(cycle_sides Q).1,(cycle_sides Q).2.1] at he
  exact he

lemma det_deriv {x y : ℝ → Plane} {u w : Plane} (σ : ℝ)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y w t) :
    HasDerivAt (fun s => det σ (x s) (y s)) (det σ u (y t) + det σ (x t) w) t := by
  have proj {z : ℝ → Plane} {a : Plane} (h : HasDerivAt z a t) (i : Fin 2) :
      HasDerivAt (fun s => z s i) (a i) t :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt t h
  convert! ((((proj hx 0).mul (proj hy 1)).sub
    ((proj hx 1).mul (proj hy 0))).const_mul σ) using 1
  unfold det
  ring

lemma a_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => rightGap (q s)) (rightGap V) t :=
  HasDerivAt.sub (show HasDerivAt (fun s => (q s).2.2) V.2.2 t from h.snd.snd)
    (show HasDerivAt (fun s => (q s).2.1) V.2.1 t from h.snd.fst)

lemma S_deriv (σ : ℝ) (h : HasDerivAt q V t) :
    HasDerivAt (fun s => S σ (q s)) (D σ (q t) V) t :=
  det_deriv σ (arms_deriv h).1 (a_deriv h)

lemma cycle_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => cycle (q s)) (cycle V) t :=
  h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)

lemma A_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => A (q s)) (-rate (q t) V) t := by
  obtain ⟨hu,hw⟩ := arms_deriv h
  convert! (hu.norm_sq.sub hw.norm_sq).neg using 1
  simp only [rate,Round.r12,Round.r13,leftGap]
  ring

/-! ## Newton’s equations for the three opposite sides -/

/-- F is G divided by the cube of length 23. U and W are the differences
between the successive values of this coefficient for the short, middle
and long sides. -/
def F (M : Masses) (Q : Bodies Plane) := M.G * (‖rightGap Q‖^3)⁻¹
def U (M : Masses) (Q : Bodies Plane) := F M Q - F M (cycle (cycle Q))
def W (M : Masses) (Q : Bodies Plane) := F M (cycle (cycle Q)) - F M (cycle Q)
def C (M : Masses) (Q : Bodies Plane) := (M.m₂+M.m₃)*F M Q + M.m₁*F M (cycle Q)

lemma force (M : Masses) (Q : Bodies Plane) :
    rightGap (M.accel Q) = (-C M Q) • rightGap Q + (M.m₁ * W M Q) • leftGap Q := by
  simp only [C,W,F,cycle,rightGap,leftGap,Masses.accel,pull,norm_sub_rev Q.1 Q.2.2]
  module

lemma factors (M : Masses) (h : Sundman.ordinary Q) (ha : 0 < A Q) (hb : 0 < B Q) :
    0 < U M Q ∧ 0 < W M Q ∧ 0 < C M Q := by
  obtain ⟨hc,ha',hb'⟩ := Sundman.lengths h
  have ord {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a^2 < b^2) :
      M.G * (b^3)⁻¹ < M.G * (a^3)⁻¹ :=
    mul_lt_mul_of_pos_left ((inv_lt_inv₀ (by positivity : 0 < b^3) (by positivity)).2
      (pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 2 (by positivity) ab) a0.le (by decide))) M.grav
  simp only [U,W,C,F,cycle,rightGap,norm_sub_rev Q.1 Q.2.2,sub_pos]
  exact ⟨ord ha' hc (B_pos.mp hb),ord hc hb' (A_pos.mp ha),
    add_pos (mul_pos (add_pos M.h₂ M.h₃) (mul_pos M.grav (by positivity)))
      (mul_pos M.h₁ (mul_pos M.grav (by positivity)))⟩

lemma P_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => P σ (q s) (v s)) (-(M.m₁*W M (q t))*S σ (q t)) t := by
  convert! det_deriv σ (a_deriv h) (a_deriv k) using 1
  rw [force]
  simp only [S,det,leftGap,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma J_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => J σ (q s) (v s)) (-(M.m₂*U M (q t))*S σ (q t)) t := by
  have kv := cycle_deriv k
  rw [cycle_accel] at kv
  have e := P_deriv (q := fun s => cycle (q s)) (v := fun s => cycle (v s)) (M := Relabel.next M) σ (cycle_deriv h) kv
  rw [S_cycle] at e
  exact e

lemma K_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => K σ (q s) (v s)) (M.m₃*(U M (q t)+W M (q t))*S σ (q t)) t := by
  have kv := cycle_deriv k
  rw [cycle_accel] at kv
  have e := J_deriv (q := fun s => cycle (q s)) (v := fun s => cycle (v s)) (M := Relabel.next M) σ (cycle_deriv h) kv
  rw [S_cycle] at e
  convert! e using 1
  simp only [U,W,Relabel.next,cycle,F]
  ring

lemma R_deriv (σ : ℝ) (h : HasDerivAt q (v t) t) (k : HasDerivAt v (M.accel (q t)) t) :
    HasDerivAt (fun s => R σ (q s) (v s))
      (S σ (v t) - C M (q t)*S σ (q t)) t := by
  convert! det_deriv σ (arms_deriv h).1 (a_deriv k) using 1
  rw [force]
  simp only [S,det,leftGap,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma cross (σ : ℝ) (Q V : Bodies Plane) :
    S σ Q*S σ V - D σ Q V*R σ Q V =
      P σ Q V*K σ Q V - R σ Q V^2 := by
  unfold S D R P K det
  ring

end ThreeBody.Release.Planar
