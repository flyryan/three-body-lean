module

public import LinePath.Pitch

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

variable {U : ℝ→ℝ}

lemma constant_line (n : ℕ) (r : ℝ) : OnLine n (fun _=>r) :=
  ⟨C r,by simp,fun _ _=>by simp⟩

lemma square_line : OnLine 2 (fun t=>t^2) :=
  ⟨X^2,by simp,fun _ _=>by simp⟩

lemma width_small (f : Frame d flat) (u : Good flat U)
    (h : n=6+k) (i : Index flat n k) :
    OnLine 2 (width (rates d) n k U) := by
  have g := u.trace f (show 4+k≤n by omega) i (constant_line 2 0)
  rw [show n-4-k=2 by omega] at g
  exact g.down _

lemma solve_width (f : Frame d flat) (u : Good flat U)
    (h : n=6+k) (i : Index flat n k) {a z : ℝ} (ha : a≠0)
    (ht : rates d n k a (U a) z=0) (hp : sweep (rates d) n k U≠0) :
    z=width (rates d) n k U a := by
  have b : 4+k≤n:=by omega
  have de : n-4-k=2:=by omega
  have aux {s:ℝ} (hs : s≠0) (x y : ℝ) :
      Everywhere 2 (fun t=>Rate d n k s 1 (U s) (t*x+t^2*y)) := by
    simpa only [mul_zero,add_zero,zero_add,de] using
      slice f b i hs (U s) 0 0 x y (fun e=>⟨u.zero e s hs,rfl⟩)
  have trace {Z : ℝ→ℝ} (g : OnLine 2 Z) :
      OnLine 2 (fun s=>Rate d n k s 1 (U s) (Z s)) := by
    rw [←de]
    exact u.trace f b i g
  have e := slope (F:=fun s w=>Rate d n k s 1 (U s) w)
    (n:=2) (by decide)
    (fun s hs=>by simpa using aux hs 1 0)
    (fun s hs=>by simpa using aux hs 0 1)
    (trace (constant_line 2 0)) (trace (constant_line 2 1)) (trace square_line) a ha z
  exact recover (e.symm.trans ht) hp

/-- Nonzero gravitational parameter and exact vanishing through order nine. -/
structure Meets (d : Seed ℝ) (a u z : ℝ) : Prop where
  nonzero : a≠0
  rows : ∀ n, 6≤n → n≤9 → ∀ k, rates d n k a u z=0

lemma meets {a u z : ℝ} (ha : a≠0)
    (h : ∀ n, 6≤n → n≤9 → output (d.change a 1 u z) n=0) :
    Meets d a u z :=
  ⟨ha,fun n i j k=>by rw [rates,Rate,h n i j,zero_div]⟩

end LinePath
