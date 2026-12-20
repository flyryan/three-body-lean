module

public import LineGuard.Corners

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

lemma Over.half (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] :
    (2 : FieldAt A)≠0 := by
  have h := (map_ne_zero (prime (FieldAt A))).mpr (show (2:F)≠0 by decide)
  simpa only [map_ofNat] using h

lemma over2 {a b c r s : ℝ} {a' b' c' : F} {r' s' : FieldAt A}
    (h : Red A a a') (k : Red A b b') (v : Red A c c') (d : Over A r r') (e : Over A s s') :
    Over A (fan2 a b c r s) (fan2 (prime _ a') (prime _ b') (prime _ c') r' s') :=
  (Over.add (Over.mul h (d.pow 2)) (((Over.sub (Over.sub k h) v).mul d).mul e)).add
    (Over.mul v (e.pow 2))

lemma over3 {a b c d r s : ℝ} {a' b' c' d' : F} {r' s' : FieldAt A}
    (h : Red A a a') (k : Red A b b') (v : Red A c c') (w : Red A d d')
    (u : Over A r r') (e : Over A s s') :
    Over A (fan3 a b c d r s) (fan3 (prime _ a') (prime _ b') (prime _ c') (prime _ d') r' s') :=
  let h₁ := (((((Over.sub k v).div (.nat 2) (Over.half A)).sub w).mul (u.pow 2)).mul e)
  let h₂ := (((((Over.add k v).div (.nat 2) (Over.half A)).sub h).mul u).mul (e.pow 2))
  (((Over.mul h (u.pow 3)).add h₁).add h₂).add (Over.mul w (e.pow 3))

namespace GridAt
variable (g : GridAt A m X l) {s r : FieldAt A}
include g

lemma bend_images (u : Over A δ r) (v : Over A t s) :
    Over A (bend X (shape δ t) (gravity m X)) (fan2 35 57 11 r s) := by
  rw [bend_interp]
  have h0 := g.quadratic (Image.shape_at .one .zero)
  rw [val_bend0] at h0
  have h1 := g.quadratic (Image.shape_at .one .one)
  rw [val_bend1] at h1
  have h2 := g.quadratic (Image.shape_at .zero .one)
  rw [val_bend2] at h2
  simpa only [map_ofNat] using over2 h0 h1 h2 u v

lemma knot_images (u : Over A δ r) (v : Over A t s) :
    Over A (knot X (shape δ t) (pair m X)) (fan3 60 16 3 32 r s) := by
  rw [knot_interp]
  have h0 := g.cubic (Image.shape_at .one .zero)
  rw [val_knot0] at h0
  have h1 := g.cubic (Image.shape_at .one .one)
  rw [val_knot1] at h1
  have h2 := g.cubic (Image.shape_at .one Red.one.neg)
  rw [val_knot2] at h2
  have h3 := g.cubic (Image.shape_at .zero .one)
  rw [val_knot3] at h3
  simpa only [map_ofNat] using over3 h0 h1 h2 h3 u v

lemma ob_images (u : Over A δ r) (v : Over A t s) :
    Over A (obstruction X (shape δ t) (gravity m X) (pair m X) l) (fan3 56 5 61 64 r s) := by
  rw [obs_interp]
  have h0 := g.other (Image.shape_at .one .zero)
  rw [val_ob0] at h0
  have h1 := g.other (Image.shape_at .one .one)
  rw [val_ob1] at h1
  have h2 := g.other (Image.shape_at .one Red.one.neg)
  rw [val_ob2] at h2
  have h3 := g.other (Image.shape_at .zero .one)
  rw [val_ob3] at h3
  simpa only [map_ofNat] using over3 h0 h1 h2 h3 u v
end GridAt

end LineGuard
