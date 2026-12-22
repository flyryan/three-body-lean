module

public import RayIndex

/-! Between two stationary dates the sine components vanish exactly.
The global grid fixes the winding number; the tail estimates then
give a decaying error, independent of how many turns are skipped. -/
@[expose] public noncomputable section
namespace Drive.Ray
open Set Real
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Burrau
open ThreeBody.Space.Tidal.Scattering ThreeBody.Release Ephem
open Seven (masses)
variable {f : ℝ → Triple3} {ν t s : ℝ} {τ : ℕ → ℝ}

lemma Model.station (m : Model f ν) (g : Index (rangeAt f) τ ν) (i : ℕ) :
    72 ≤ τ i ∧ S f (τ i) = 0 ∧ 0.98 ≤ |C f (τ i)| := by
  obtain ⟨h,z⟩ := (g.critical _).mpr ⟨i,rfl⟩
  obtain ⟨b,hb,d⟩ := m.velocity h
  rw [d.deriv] at z
  have y := (mul_eq_zero.mp z).resolve_left hb.ne'
  obtain ⟨j,hj⟩ := m.cover h
  have a := (m.locate hj (by rw [signal,y,mul_zero])).2.2
  refine ⟨h,y,?_⟩
  have e := neg_le_abs (signAt j*C f (τ i))
  rw [abs_mul,signAt,abs_pow,abs_neg,abs_one,one_pow,one_mul] at e
  unfold signAt at a
  linarith only [a,e]

lemma Model.separation (m : Model f ν) (g : Index (rangeAt f) τ ν) (i : ℕ) :
    32.6+0.9*i ≤ outgoing.gap (f (τ i)) := by
  have ht := (m.station g i).1
  have a := (m.arc _ ht).growth
  have b := (abs_le.mp (g.phase i)).1
  unfold target at b
  have c := mul_le_mul_of_nonneg_right
    (show ν ≤ 7.305279 by linarith only [(abs_le.mp g.rate).2]) (sub_nonneg.mpr ht)
  rw [show outgoing.v = 43/20 from rfl] at a
  linarith only [m.launch.gap,a,b,c,pi_gt_d20,
    mul_le_mul_of_nonneg_left pi_gt_d20.le (Nat.cast_nonneg i),Nat.cast_nonneg (α:=ℝ) i]

private lemma charge {P : Triple3} {d c b : ℝ} (p : 0 < d)
    (h : d ≤ outgoing.gap P) (z : 0 ≤ c) (r : c ≤ 2*(43/20)*b) :
    outgoing.tail c P ≤ b/d^2 := by
  change c/(2*(43/20)*outgoing.gap P^2) ≤ _
  rw [← div_div]
  have q : c/(2*(43/20)) ≤ b := (div_le_iff₀ (by norm_num : (0:ℝ)<2*(43/20))).mpr
    (by linarith only [r])
  exact div_le_div₀ (le_trans (by positivity) q) q (by positivity) (pow_le_pow_left₀ p.le h 2)

lemma Model.interval (m : Model f ν) {d : ℝ} (p : 0 < d)
    (i : s ∈ Icc 72 t) (h : d ≤ outgoing.gap (f s))
    (z : S f s = 0) (y : S f t = 0) :
    ∃ x : ℝ, |x-ν*(t-s)| ≤ 4.8/d^2 ∧ |sin x| * |C f s| ≤ 1.8/d^2 := by
  have ht := i.1.trans i.2
  have a := m.arc t ht
  have r := m.rates ht
  obtain ⟨θ,w⟩ := lift a
  have b := feeS_pos outgoing (A:=4.1) (by norm_num)
  have c := feeC_pos outgoing
  refine ⟨θ t-θ s,?_,?_⟩
  · have e := mean_between a w i r m.launch.cost.reserve m.tail
    unfold S at z y
    rw [z,y,show θ t-0-ν*(t-72)-(θ s-0-ν*(s-72)) = θ t-θ s-ν*(t-s) by ring] at e
    apply e.trans
    apply charge p h
    · unfold clockFee
      rw [gm_first]
      positivity
    rw [clockFee,feeS,gm_first,constants.1]
    norm_num [masses,outgoing]
  have e := tail_between (F:=fun u => Scattering.turn (S f u) (C f u) (θ t-θ u))
    a i (add_pos b c).le (by
      intro u hu
      exact ⟨_,(rotated a w hu).1,(sine_le _ _ _).trans
        (fee (a.restrict hu) (r.root u hu))⟩)
  simp only [Scattering.turn,smul_eq_mul,sub_self,sin_zero,z,y,mul_zero,zero_mul,
    add_zero,zero_add,zero_sub,abs_neg,abs_mul] at e
  apply e.trans
  apply charge p h (add_pos b c).le
  rw [feeS,feeC,gm_first,constants.1]
  norm_num [masses,outgoing]

private lemma unwrap {x y c u : ℝ} {k : ℕ} (a : |y-k*π| ≤ 0.032)
    (b : |x-y| ≤ 4.8*u) (e : |sin x| * c ≤ 1.8*u) (hc : 0.98 ≤ c)
    (small : u ≤ 0.001) : |y-k*π| ≤ 7*u := by
  let z := x-k*π
  have hz : |z| ≤ 0.04 := (abs_sub_le x y _).trans (by linarith only [a,b,small])
  have h := mul_le_mul_of_nonneg_left hc (abs_nonneg (sin x))
  have v : |sin z| = |sin x| := by
    simp [z,sin_sub_nat_mul_pi,abs_mul,abs_pow]
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hz 2) (abs_nonneg z)
  have q : |z| ≤ 2*u := by
    linarith only [t,v,h,e,abs_sub_sin_le z,abs_nonneg z,
      show |z| ≤ |z-sin z|+|sin z| by simpa using abs_add_le (z-sin z) (sin z)]
  refine (abs_sub_le y x _).trans ?_
  rw [abs_sub_comm y]
  change |x-y|+|z| ≤ _
  linarith only [q,b,abs_nonneg z]

/-- A uniform-in-stride estimate relative to the common frequency. -/
theorem Model.run (m : Model f ν) (g : Index (rangeAt f) τ ν) (i k : ℕ) :
    |ν*(τ (i+k)-τ i)-k*π| ≤ 7*(1/(32.6+0.9*i)^2) := by
  obtain ⟨hs,z,c⟩ := m.station g i
  have y := (m.station g (i+k)).2.1
  obtain ⟨x,a,b⟩ := m.interval (by positivity) ⟨hs,g.order.monotone (Nat.le_add_right i k)⟩
    (m.separation g i) z y
  apply unwrap _ (by rw [← mul_div_assoc,mul_one]; exact a)
    (by rw [← mul_div_assoc,mul_one]; exact b) c
  · exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 32.6)
        (le_add_of_nonneg_right (by positivity)) 2)).trans (by norm_num)
  have l := abs_le.mp (g.phase i)
  have r := abs_le.mp (g.phase (i+k))
  unfold target at l r
  push_cast at r
  exact abs_le.mpr (by constructor <;> linarith only [l.1,l.2,r.1,r.2])

theorem Model.durations (m : Model f ν) (g : Index (rangeAt f) τ ν) (i k : ℕ) :
    |(τ (i+2*k)-τ (i+k))-(τ (i+k)-τ i)| ≤ 2/(32.6+0.9*i)^2 := by
  have e := m.run g (i+k) k
  rw [show i+k+k = i+2*k by omega] at e
  have h : 1/(32.6+0.9*((i+k:ℕ):ℝ))^2 ≤ 1/(32.6+0.9*i)^2 := by gcongr; omega
  have a := abs_le.mp (e.trans (mul_le_mul_of_nonneg_left h (by norm_num)))
  have b := abs_le.mp (m.run g i k)
  have v := mul_le_mul_of_nonneg_right (show 7 ≤ ν by linarith only [(abs_le.mp m.rate).1])
    (show (0:ℝ) ≤ 2/(32.6+0.9*(i:ℝ))^2 by positivity)
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ m.pos).mp <;>
    simp only [div_eq_mul_inv] at a b v ⊢ <;> linarith only [a.1,a.2,b.1,b.2,v]

end Drive.Ray
