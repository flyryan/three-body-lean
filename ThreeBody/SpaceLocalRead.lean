module

public import ThreeBody.SpaceLocalGuess
public import ThreeBody.SpaceSharedExtract

/-! # Reading an entire interval from a finite Taylor model -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open Horizon.Shared (Point)
variable {C : Config} {a : Jet} {b : Row Jet} {p : Params Cell} {L l h q ε : ℚ}
  {f : ℝ → Phase} {A : Sphere} {T : ℝ}

def ratEval : Coeff → ℚ → ℚ
  | [],_ => 0
  | c::p,u => c + u * ratEval p u

lemma cast_eval (p : Coeff) (u : ℚ) : (ratEval p u : ℝ) = ev p u := by
  induction p with
  | nil => simp [ratEval,ev]
  | cons c p ih => simp [ratEval,ev,ih]

def value (C : Config) (u : ℚ) (v : Jet) := ratEval v.p u / 2^C.bits
def uncertainty (C : Config) (v : Jet) : ℚ := (v.rad:ℚ) * 2^C.growth / 2^C.bits

lemma change_bound (p : Coeff) (hl : 0 ≤ y) (hu : x ≤ 1) (hy : y ≤ x) :
    |ev p x - ev p y| ≤ cost (derivative p) * (x-y) := by
  rcases hy.eq_or_lt with rfl | h
  · simp
  have hc : Continuous (ev p) :=
    continuous_iff_continuousAt.mpr fun t => (ev_deriv p t).continuousAt
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope (ev p) (ev (derivative p)) h hc.continuousOn
    (fun t _ => ev_deriv _ t)
  have hv := ev_bound (derivative p) (show a ∈ Icc (0:ℝ) 1 from
    ⟨hl.trans ha.1.le,ha.2.le.trans hu⟩)
  rw [he,abs_div,abs_of_pos (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)] at hv
  exact hv

lemma nearby (hi : Inside C x a y) (hx : x ∈ Icc (0:ℝ) 1)
    (hl : 0 ≤ l) (hxl : l ≤ x) :
    |y - (value C l a:ℝ)| ≤ ((a.rad:ℝ)*2^C.growth + cost (derivative a.p)*(x-l)) /
      unit C.bits := by
  have h := change_bound a.p (Rat.cast_nonneg.mpr hl) hx.2 hxl
  have hu := mul_le_mul_of_nonneg_left (weight_bounds C.growth hx).2
    (show (0:ℝ) ≤ a.rad by positivity)
  have hb := (abs_sub_le _ (ev a.p x) _).trans (add_le_add (hi.trans hu) h)
  have hv : (value C l a:ℝ) = ev a.p l / unit C.bits := by
    simp only [value,Rat.cast_div,cast_eval,Rat.cast_pow,Rat.cast_ofNat,unit]
  rw [hv,le_div_iff₀ (unit_pos _),mul_comm,←abs_of_pos (unit_pos C.bits),←abs_mul,
    abs_of_pos (unit_pos _),mul_sub,mul_div_cancel₀ _ (unit_pos _).ne']
  exact hb

lemma value_ok (hq : (q:ℝ) ∈ Icc (0:ℝ) 1) (hi : Inside C q a y) :
    |y - (value C q a:ℝ)| ≤ (uncertainty C a:ℝ) := by
  have he := nearby hi hq (Rat.cast_nonneg.mp hq.1) le_rfl
  simpa [uncertainty,unit] using he

lemma peak_aux (v : Coord → ℕ) (l : List Coord) (a : ℕ) :
    let r := l.foldl (fun c i => max c (v i)) a
    a ≤ r ∧ ∀ i ∈ l, v i ≤ r := by
  induction l generalizing a with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons,List.mem_cons]
    have h := ih (max a (v j))
    refine ⟨(le_max_left _ _).trans h.1,?_⟩
    intro i hi
    rcases hi with rfl | hi
    · exact (le_max_right _ _).trans h.1
    exact h.2 i hi

lemma peak (v : Coord → ℕ) (i : Coord) : v i ≤ largest v :=
  (peak_aux v Circuit.coordinates 0).2 i (Circuit.enumerated i)

def snapshot (C : Config) (b : Row Jet) (q : ℚ) : Point := ⟨mapRow (value C q) b⟩

def radius (C : Config) (b : Row Jet) (l h : ℚ) : ℚ :=
  let r := largest fun i => (output b i).rad
  let w := largest fun i => cost (derivative (output b i).p)
  2 * ((r:ℚ)*2^C.growth + w*(h-l)) / 2^C.bits

theorem near_snapshot (hc : Tracks (Inside C x) (output b) A) (hl : 0 ≤ l)
    (hh : h ≤ 1) (hu : x ∈ Icc (l:ℝ) (h:ℝ)) :
    ‖A - (snapshot C b l).real‖ ≤ (radius C b l h:ℝ) := by
  have h₀ : (0:ℝ) ≤ l := Rat.cast_nonneg.mpr hl
  have h₁ : (h:ℝ) ≤ 1 := by exact_mod_cast hh
  have hs := sub_nonneg.mpr (hu.1.trans hu.2)
  simp only [radius,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_add,Rat.cast_natCast,Rat.cast_sub,mul_div_assoc]
  apply Point.error (by positivity)
  intro i
  rw [snapshot,←map_output]
  refine (nearby (hc i) ⟨h₀.trans hu.1,hu.2.trans h₁⟩ hl hu.1).trans ?_
  apply div_le_div_of_nonneg_right _ (unit_pos _).le
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (mul_le_mul ?_ (sub_le_sub hu.2 le_rfl) (sub_nonneg.mpr hu.1) (by positivity))
  · exact_mod_cast peak (fun i => (output b i).rad) i
  exact_mod_cast peak (fun i => cost (derivative (output b i).p)) i

end Local

end ThreeBody.Space
