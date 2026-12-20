module

public import LineGuard.Linear

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
variable {l a w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

section
variable (m X T Y : Vec ℝ)

def tilt (X T : Vec ℝ) (i j : Label) :=
  baseEdges X i j * ((T j-T i)/(X j-X i))

def warp (X T : Vec ℝ) (i j : Label) :=
  baseEdges X i j * ((T j-T i)/(X j-X i))^2

def pair (m X T : Vec ℝ) := act m (tilt X T)

lemma pair_comm : pair m X T Y=pair m X Y T := by
  have h (i j) : m j*tilt X T i j*(Y j-Y i) = m j*tilt X Y i j*(T j-T i) := by
    unfold tilt; ring
  funext i
  simp only [pair,act_entry,accel,h]

lemma tilt_x : pair m X T X=gravity m X T := by
  have h (i j) : m j*tilt X T i j*(X j-X i) = m j*baseEdges X i j*(T j-T i) := by
    unfold tilt
    by_cases e:X j-X i=0
    · simp [baseEdges,e]
    · rw [mul_assoc _ _ (X j-X i),mul_assoc _ _ (X j-X i),div_mul_cancel₀ _ e,mul_assoc]
  funext i
  simp only [pair,gravity,act_entry,accel,h]

lemma unit_tilt : pair m X X =gravity m X := by
  apply LinearMap.ext
  intro u
  rw [pair_comm,tilt_x]

lemma warp_x : act m (warp X T) X=pair m X T T := by
  have h (i j) : m j*warp X T i j*(X j-X i) = m j*tilt X T i j*(T j-T i) := by
    unfold warp tilt
    by_cases e:X j-X i=0
    · simp [e]
    · field_simp
  funext i
  simp only [pair,act_entry,accel,h]

lemma pair_add (x : Vec ℝ) : pair m X (T+Y) x=pair m X T x + pair m X Y x := by
  rw [pair_comm,map_add,pair_comm m X x T,pair_comm m X x Y]

lemma pair_scale (x : Vec ℝ) (s : ℝ) : pair m X (s • T) x=s • pair m X T x := by
  rw [pair_comm,map_smul,pair_comm m X x T]

lemma act_add (d g : Pairs ℝ) : act m (d+g) X=act m d X + act m g X :=
  map_add (act_op m X) d g

lemma act_scale (d : Pairs ℝ) (s : ℝ) : act m (s • d) X=s • act m d X :=
  map_smul (act_op m X) s d

lemma act_zero : act m 0 X=0 := map_zero (act_op m X)

end

end LineGuard
