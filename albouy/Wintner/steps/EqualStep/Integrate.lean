module

public import EqualStep.Regular

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}

/-- Coefficients of a primitive after removing its arbitrary constant. -/
def prim (k : ℕ) (s : ps) := PowerSeries.mk (fun j => -cf j s / ((j:ℝ)+k))

lemma primitive_c (j : ℕ) (a : ℝ) :
    primitive j (C a)=C (-a/(j:ℝ)) := by
  by_cases e : j=0
  · subst j; simp [primitive]
  have hx : (primitive j (C a)).natDegree≤0 :=
    (primitive_degree j (C a)).trans (by simp)
  have h := primitive_eq j (by omega) (C a)
  rw [eq_C_of_natDegree_le_zero hx,derivative_C,zero_sub,← map_mul,← map_neg] at h
  apply C_injective at h
  rw [eq_C_of_natDegree_le_zero hx]
  congr 1
  apply (eq_div_iff (by exact_mod_cast e : (j:ℝ)≠0)).mpr
  exact (mul_comm _ _).trans (neg_eq_iff_eq_neg.mp h)

lemma prim_deck (k : ℕ) (s : ps) : Horizon.liftOp k (coeffs s)=coeffs (prim k s) := by
  funext j
  simp [coeffs,Horizon.liftOp,prim,primitive_c]

lemma Matches.raise (b : Matches n f s) (e : 0<k)
    (d : ∀ᶠ t in atTop, HasDerivAt g (f t / t^k / t) t)
    (l : Tendsto g atTop (𝓝 a)) :
    Matches n (fun t => t^k*(g t-a)) (prim k s) := by
  rw [Matches,←prim_deck]
  exact Fits.raise b e d l

lemma Matches.first (h : Matches n f s) (l : Tendsto f atTop (𝓝 a)) :
    cf 0 s=a := tendsto_nhds_unique h.value l

lemma Matches.keep (b : Matches n f s) (z : Tendsto f atTop (𝓝 0))
    (l : Tendsto g atTop (𝓝 a)) (d : ∀ᶠ t in atTop, HasDerivAt g (f t/t) t) :
    Matches n g (prim 0 s+pc a) := by
  rcases Nat.eq_zero_or_pos n with e|e
  · subst n
    refine ⟨fun i _ => by simp [coeffs],?_⟩
    simpa [coeffs,Tiny,Horizon.cut,prim] using l.sub_const a
  obtain ⟨c,h⟩ := Fits.lift b (r:=0) (by simp [coeffs,b.first z]) (by omega) (by simpa using d)
  rw [prim_deck] at h
  simp only [pow_zero,one_mul] at h
  have h₀ : Matches n (fun t => g t-c) (prim 0 s) := h
  have hl : Tendsto (fun t => g t-c) atTop (𝓝 0) := by simpa [prim] using h₀.value
  have hc := sub_eq_zero.mp (tendsto_nhds_unique (l.sub_const c) hl)
  subst c
  simpa only [sub_add_cancel] using h₀.add (const a n)

end EqualStep
