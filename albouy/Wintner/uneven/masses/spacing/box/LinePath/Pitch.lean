module

public import LinePath.Curves

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

/-- Normalized determinants, with free gravitational, pitch and speed data. -/
abbrev Table (R : Type) := ℕ → ℕ → R → R → R → R

section
variable {R : Type} [Zero R] [One R] [Sub R] [Div R] (T : Table R)

def pivot := T 6 1 1 1 0 - T 6 1 1 0 0

def pitch (a : R) := (0 - T 6 1 a 0 0) / pivot T

def sweep (n k : ℕ) (U : R→R) := T n k 1 (U 1) 1 - T n k 1 (U 1) 0

def width (n k : ℕ) (U : R→R) (a : R) :=
  (0 - T n k a (U a) 0) / sweep T n k U

end

def rates (d : Seed ℝ) : Table ℝ := fun n k a u z=>Rate d n k a 1 u z

lemma recover {x y c : ℝ} (e : y+x*c=0) (h : c≠0) :
    x=(0-y)/c := (eq_div_iff h).2 (by linear_combination e)

lemma pitch_small (f : Frame d False) : Good False (pitch (rates d)) := by
  have z : OnLine 1 (fun a=>rates d 6 1 a 0 0) := by
    simpa only [mul_zero,add_zero,rates] using
      curve f (n:=6) (k:=1) (by decide) (.inl rfl) 0 0 0 0 0 (fun h=>h.elim)
  exact ⟨z.down _,fun h=>h.elim⟩

lemma zero_pitch : Good True (fun _=>0) :=
  ⟨⟨0,by simp,fun _ _=>by simp⟩,fun _ _ _=>rfl⟩

lemma pitch_value (f : Frame d False) {a : ℝ} (ha : a≠0) (u z : ℝ) :
    rates d 6 1 a u z = rates d 6 1 a 0 0 + u*pivot (rates d) := by
  have path {s:ℝ} (hs:s≠0) := slice f (n:=6) (k:=1) (by decide) (.inl rfl) hs
  have dot := curve f (n:=6) (k:=1) (by decide) (.inl rfl)
  have r : Everywhere 1 (fun t=>rates d 6 1 a u (t^2*z)) := by
    simpa only [rates,mul_zero,add_zero,zero_add] using path ha u 0 0 0 z (fun h=>h.elim)
  have e := affine (n:=1) one_pos r (by simpa only [pow_one] using r) (-1)
  norm_num at e
  have b (s:ℝ) (hs : s≠0) : Everywhere 1 (fun t=>rates d 6 1 s t 0) := by
    simpa only [rates,mul_zero,mul_one,add_zero,zero_add] using path hs 0 1 0 0 0 (fun h=>h.elim)
  have c (v w : ℝ) : OnLine 1 (fun t=>rates d 6 1 t (v+t*w) 0) := by
    simpa only [rates,mul_zero,add_zero] using dot v w 0 0 0 (fun h=>h.elim)
  have he := slope (F:=fun t v=>rates d 6 1 t v 0) one_pos b
    (fun s hs=>by simpa only [pow_one] using b s hs)
    (by simpa using c 0 0) (by simpa using c 1 0)
    (by simpa using c 0 1) a ha u
  change _ = rates d 6 1 a 0 0 + u*pivot (rates d) at he
  rw [←he]
  linear_combination e/2

lemma solve_pitch (f : Frame d False) {a u z : ℝ} (ha : a≠0)
    (h : rates d 6 1 a u z=0) (hp : pivot (rates d)≠0) : u=pitch (rates d) a := by
  rw [pitch_value f ha] at h
  exact recover h hp

end LinePath
