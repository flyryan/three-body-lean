module

public import LinePath.Eliminate

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

section
variable {R : Type} [Zero R] [One R] [Add R] [Sub R] [Mul R] [Div R]
    (s : ℕ→R) (T : Table R)

def residualTilt :=
  let U:=pitch T
  let Z:=width T 7 1 U
  eliminate s (fun a=>T 8 1 a (U a) (Z a)) (fun a=>T 9 1 a (U a) (Z a))

def residualFlat :=
  let Z:=width T 8 2 (fun _=>0)
  eliminate s (fun a=>a*T 7 1 a 0 (Z a)) (fun a=>T 9 1 a 0 (Z a))

end

/-- A necessary scalar equation for a half-shear solution. -/
theorem tilt {a u z : ℝ} (f : Frame d False) (h : Meets d a u z)
    (first : pivot (rates d)≠0)
    (next : sweep (rates d) 7 1 (pitch (rates d))≠0) :
    residualTilt embed (rates d)=0 := by
  let U:=pitch (rates d)
  let Z:=width (rates d) 7 1 U
  have tu : u=U a := solve_pitch f h.nonzero (h.rows 6 le_rfl (by decide) 1) first
  have gu := pitch_small f
  have tz : z=Z a := solve_width f gu (n:=7) (k:=1) rfl (.inl rfl)
    h.nonzero (by have y := h.rows 7 (by decide) (by decide) 1; rw [tu] at y; exact y) next
  have gz : OnLine 2 Z := width_small f gu (n:=7) (k:=1) rfl (.inl rfl)
  have gh (n : ℕ) (hn : 6≤n) (hm : n≤9) :
      rates d n 1 a (U a) (Z a)=0 := by rw [←tu,←tz]; exact h.rows n hn hm 1
  exact eliminate_zero
    (gu.trace f (n:=8) (k:=1) (by decide) (.inl rfl) gz)
    (gu.trace f (n:=9) (k:=1) (by decide) (.inl rfl) gz)
    h.nonzero (gh 8 (by decide) (by decide)) (gh 9 (by decide) le_rfl)

/-- The straight-shear case uses order eight to eliminate the squared speed.
Order seven then gives a quadratic, promoted to a cubic for a common test. -/
theorem straight {a z : ℝ} (f : Frame d True) (h : Meets d a 0 z)
    (next : sweep (rates d) 8 2 (fun _=>0)≠0) :
    residualFlat embed (rates d)=0 := by
  let Z:=width (rates d) 8 2 (fun _=>0)
  have t : Index True 8 2:=.inr ⟨rfl,rfl,trivial⟩
  have tz : z=Z a := solve_width f zero_pitch rfl t h.nonzero
    (h.rows 8 (by decide) (by decide) 2) next
  have gz : OnLine 2 Z := width_small f zero_pitch rfl t
  have gh (n : ℕ) (hn : 6≤n) (hm : n≤9) :
      rates d n 1 a 0 (Z a)=0 := by rw [←tz]; exact h.rows n hn hm 1
  exact eliminate_zero
    (zero_pitch.trace f (n:=7) (k:=1) (by decide) (.inl rfl) gz).raise
    (zero_pitch.trace f (n:=9) (k:=1) (by decide) (.inl rfl) gz)
    h.nonzero (mul_eq_zero_of_right _ (gh 7 (by decide) (by decide)))
    (gh 9 (by decide) le_rfl)

end LinePath
