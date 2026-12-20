module

public import LineGuard.Finite
public import LineGuard.Generic

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

open Edges

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {x y l b c d : ℝ}

structure PlaneAt (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (x y l b c d : ℝ) : Prop where
  base : Red A x 3
  endpt : Red A y 6
  rate : Red A l 8
  second : Red A b 52
  third : Red A c 21
  fourth : Red A d 780

set_option maxHeartbeats 600000 in
lemma Centrality.residue (p : Centrality x y l 195 b c d)
    (hx : Red A x 3) (hy : Red A y 6) (hl : Red A l 8) :
    PlaneAt A x y l b c d := by
  have h₁ : Red A 1 1 := .one
  have h₂ : Red A 2 2 := .nat 2
  have ha : Red A 195 195 := .nat 195
  let v := form x y
  let u := form (3:F) 6
  have r₁ : Red A v.P u.P := h₁.div (.nat 4) (by decide)
  have r₂ : Red A v.Q u.Q := h₁.div (hx.pow 2) (by decide)
  have r₃ : Red A v.R' u.R' := h₁.div (hy.pow 2) (by decide)
  have r₄ : Red A v.S u.S := h₁.div ((hx.sub h₂).pow 2) (by decide)
  have r₅ : Red A v.T u.T := h₁.div ((hy.sub h₂).pow 2) (by decide)
  have r₆ : Red A v.U u.U := h₁.div ((hy.sub hx).pow 2) (by decide)
  have r₇ : Red A v.den u.den := (r₆.sub r₅).add r₄
  have r₈ : Red A v.pf u.pf := ((r₁.mul r₆).sub (r₂.mul r₅)).add (r₃.mul r₄)
  have hd : u.den≠0 := by unfold u;decide +kernel
  have hp : u.pf≠0 := by unfold u;decide +kernel
  have w : Red A (v.origin x y l 195) (u.origin 3 6 8 195) :=
    (((((h₂.mul r₆).sub (hx.mul r₅)).add (hy.mul r₄)).mul hl).sub (r₈.mul ha)).div r₇ hd
  have w₁ := w.sub (h₂.mul hl)
  have w₂ := w.sub (hx.mul hl)
  have w₃ := w.sub (hy.mul hl)
  have rb : Red A (v.B x y l 195) (u.B 3 6 8 195) :=
    (((r₆.mul w).sub (r₃.mul w₂)).add (r₂.mul w₃)).div r₈ hp
  have rc : Red A (v.C x y l 195) (u.C 3 6 8 195) :=
    (((r₅.neg.mul w).add (r₃.mul w₁)).sub (r₁.mul w₃)).div r₈ hp
  have rd : Red A (v.D x y l 195) (u.D 3 6 8 195) :=
    (((r₄.mul w).sub (r₂.mul w₁)).add (r₁.mul w₂)).div r₈ hp
  rw [show u.B 3 6 8 195=52 by unfold u;decide +kernel] at rb
  rw [show u.C 3 6 8 195=21 by unfold u;decide +kernel] at rc
  rw [show u.D 3 6 8 195=780 by unfold u;decide +kernel] at rd
  obtain ⟨he,hf,hg⟩:=p.recover_all
  rw [he,hf,hg]
  exact ⟨hx,hy,hl,rb,rc,rd⟩

end LineGuard
