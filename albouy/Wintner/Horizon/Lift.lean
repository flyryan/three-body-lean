module

public import Horizon.Primitive

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

def liftOp (r : ℕ) (p : Deck) : Deck := fun i => primitive (i+r) (p i)

variable {r n : ℕ} {f g : ℝ → ℝ} {p : Deck} {a : ℝ}

lemma Fits.origin (b : Fits f p n) (h : Tendsto f atTop (𝓝 a)) : p 0 = C a :=
  (eq_C_of_natDegree_le_zero (b.degree 0 (by omega))).trans
    (congrArg C (tendsto_nhds_unique b.value h))

lemma lift_deriv (h : r=0 → p 0=0) {t : ℝ} (ht : 0<t) (n : ℕ) :
    HasDerivAt (fun x => cut (liftOp r p) n x / x^r) (cut p n t / t^r / t) t := by
  have eq (x : ℝ) (q : Deck) :
      cut q n x / x^r = ∑ i∈Finset.range (n+1), (q i).eval (Real.log x)/x^(i+r) := by
    simp only [cut,div_eq_mul_inv,Finset.sum_mul,pow_add,mul_inv_rev,←mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [eq]
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine HasDerivAt.fun_sum ?_
  intro i _
  have u : derivative (liftOp r p i) - C ((i+r:ℕ):ℝ) * liftOp r p i=p i := by
    rcases Nat.eq_zero_or_pos (i+r) with z | b
    · have e : r=0 := by omega
      have k : i=0 := by omega
      subst i
      simp [liftOp,e,h e,primitive]
    exact primitive_eq _ b _
  rw [←div_eq_mul_inv,←u]
  exact differentiate ht _ _

lemma Fits.lift (b : Fits f p n) (l : r=0 → p 0=0) (k : 0<n+r)
    (d : ∀ᶠ t in atTop, HasDerivAt g (f t / t^r / t) t) :
    ∃ a, Fits (fun t => t^r*(g t-a)) (liftOp r p) n := by
  have der : ∀ᶠ t in atTop, HasDerivAt (fun x => g x-cut (liftOp r p) n x / x^r)
      ((f t-cut p n t)/t^r/t) t := by
    filter_upwards [d,eventually_gt_atTop 0] with t ht v
    rw [sub_div,sub_div]
    exact ht.fun_sub (lift_deriv l v n)
  have y : Tendsto (fun t => t^((n+r:ℕ):ℝ)*(t*((f t-cut p n t)/t^r/t))) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ b.rem
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.rpow_natCast,pow_add]
    field_simp
  obtain ⟨a,m⟩ := integrated (by exact_mod_cast k) der y
  refine ⟨a,⟨fun i w => (primitive_degree _ _).trans (b.degree i w),m.congr' ?_⟩⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [Real.rpow_natCast,pow_add]
  field_simp
  ring

lemma Fits.raise (b : Fits f p n) (e : 0<r)
    (d : ∀ᶠ t in atTop, HasDerivAt g (f t / t^r / t) t)
    (l : Tendsto g atTop (𝓝 a)) :
    Fits (fun t => t^r*(g t-a)) (liftOp r p) n := by
  obtain ⟨z,h⟩ := b.lift (r:=r) (by omega) (by omega) d
  have t : Tendsto (fun t => g t-z) atTop (𝓝 0) := by
    refine (h.value.div_atTop (tendsto_pow_atTop (α:=ℝ) e.ne')).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp
  have := sub_eq_zero.mp (tendsto_nhds_unique (l.sub_const z) t)
  rwa [this]

end Horizon
