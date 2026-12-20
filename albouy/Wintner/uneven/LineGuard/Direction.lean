module

public import LineGuard.TestAt
public import LineGuard.Sixth
public import LineGuard.Scale

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {n k : ℕ} {s : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {T X Y Z : Vec ℝ} {T' X' Y' Z' : Vec F}

section
variable {K : Type} [Field K] [CharP K 67] {d s : K}

lemma at67 : (67:K)=0 := by exact_mod_cast CharP.cast_eq_zero K 67

lemma roots2 (z : fan2 35 57 11 d s=0) : s=14*d ∨ s=52*d := by
  have h : (11:K)≠0 := by
    simpa only [map_ofNat] using ((map_ne_zero (prime K)).mpr (show (11:F)≠0 by decide))
  have eq : fan2 35 57 11 d s=11*((s-14*d)*(s-52*d)) := by
    unfold fan2
    linear_combination (-119*d^2+11*d*s)* (at67 (K:=K))
  rw [eq,mul_eq_zero,or_iff_right h,mul_eq_zero,sub_eq_zero,sub_eq_zero] at z
  exact z

lemma roots3 (z : fan3 56 5 61 64 d s=0) : s=10*d ∨ s=38*d ∨ s=56*d := by
  have h : (64:K)≠0 := by
    simpa only [map_ofNat] using ((map_ne_zero (prime K)).mpr (show (64:F)≠0 by decide))
  have k : (2:K)≠0 := by
    simpa only [map_ofNat] using ((map_ne_zero (prime K)).mpr (show (2:F)≠0 by decide))
  have eq : fan3 56 5 61 64 d s=64*((s-10*d)*((s-38*d)*(s-56*d))) := by
    unfold fan3
    apply mul_left_cancel₀ k
    field_simp
    linear_combination (20328*d^3-2932*d^2*s+99*d*s^2)*2*(at67 (K:=K))
  rw [eq,mul_eq_zero,or_iff_right h,mul_eq_zero,mul_eq_zero,sub_eq_zero,
    sub_eq_zero,sub_eq_zero] at z
  exact z
end

local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (shape δ t)
local notation "M₀" => (gravity m X₀)
local notation "H₀" => (pair m X₀)
variable {g : ℝ}

theorem Family.low (f : Family m j₂ j₃ l a β δ t p g) (u : Balanced m j₂ j₃ l) :
    β * bend X₀ T₀ M₀=0 ∧
      (1-4*β^2)*knot X₀ T₀ H₀+p*bend X₀ T₀ M₀/4=0 ∧
      (β=0 → obstruction X₀ T₀ M₀ H₀ l=0) := by
  obtain ⟨J,P,L,N,C⟩:=f.data 1 one_ne_zero
  simp only [one_mul] at C
  exact ⟨C.fourth u f.scale,C.fifth u f.scale,fun e=>C.sixth u e f.scale⟩

theorem Family.unit (f : Family m j₂ j₃ l a β δ t p g) (u : Balanced m j₂ j₃ l)
    (h : GridAt A m X₀ l) {r s : FieldAt A} (d : Over A δ r) (e : Over A t s)
    (ne : r≠0 ∨ s≠0) : r≠0 := by
  intro z
  have hs := ne.resolve_left (not_not.mpr z)
  by_cases b : β=0
  · have C := (h.ob_images d e).eq Over.zero ((f.low u).2.2 b)
    apply hs
    rcases roots3 C with h|h|h <;> rw [h,z,mul_zero]
  · have C := (h.bend_images d e).eq Over.zero ((mul_eq_zero.mp (f.low u).1).resolve_left b)
    apply hs
    rcases roots2 C with h|h <;> rw [h,z,mul_zero]

theorem Family.normal (f : Family m j₂ j₃ l a β δ t p g) (u : Balanced m j₂ j₃ l)
    (h : GridAt A m X₀ l) :
    ∃ a' t' p' g', ∃ s : FieldAt A, Family m j₂ j₃ l a' β 1 t' p' g' ∧ Over A t' s := by
  obtain ⟨r,nr,c,w,j,y⟩ := LineGuard.scale A (![δ,t] : Fin 2 → ℝ) (by
    rcases f.depth with b|b
    · exact ⟨0,b⟩
    · exact ⟨1,b⟩)
  have u₁ := f.adjust nr
  have d : Over A (r*δ) (c 0) := w 0
  have b : Over A (r*t) (c 1) := w 1
  have n := u₁.unit u h d b (by
    fin_cases j
    · left; exact y ▸ one_ne_zero
    · right; exact y ▸ one_ne_zero)
  have v := d.nonzero n
  have g₁ := u₁.adjust (inv_ne_zero v)
  rw [inv_mul_cancel₀ v] at g₁
  exact ⟨_,_,_,_,_,g₁,(d.inv n).mul b⟩

end LineGuard
