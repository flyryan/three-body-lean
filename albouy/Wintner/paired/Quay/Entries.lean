module

public import Quay.Column

@[expose] public section
noncomputable section
namespace Quay
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "fn" => (ℝ→ℝ)
variable {f g h k : fn} {A B C E F K H : ps} {x a b c : ℝ}
variable {X Y:Path} {i j o l f' g' i' j':fn}
variable {U V:Mat}
variable {Z:Path}
open Stern
variable {e₁ e₂:Edge} {M S J U₀ W:ℝ}
namespace Chart
variable (r:Chart X Y e₁ e₂ J U₀ W)
include r

lemma cancel (h:pc (orient e₁ e₂)*A=pc (orient e₁ e₂)*B) : A=B := by
  have u:pc (orient e₁ e₂)≠0:=by simpa using r.apart
  exact mul_left_cancel₀ u h

lemma drift_a : ∃ K, Read (drift X Y).a K ∧ Ray K 1 J := by
  obtain ⟨K,p,h⟩:=r.solve_left r.left.u r.right.u
  have b : pc e₁.a*line e₂.b e₂.y-line e₁.b e₁.y*pc e₂.a=
      pc (orient e₁ e₂)*line 1 U₀:=by
    simp only [orient,line,r.first.side,r.second.side,map_mul,map_one,map_sub];ring
  rw [b] at h
  refine ⟨K,p,?_⟩
  apply r.cancel
  have z:line 1 U₀≠0:=by simpa [line] using ray_unit U₀
  apply mul_left_cancel₀ z
  simp only [factor,line,map_one] at h ⊢
  linear_combination h

lemma drift_c : Read (drift X Y).c 0 := by
  obtain ⟨K,p,h⟩:=r.solve_left r.left.v r.right.v
  have b : pc e₁.b*line e₂.b e₂.y-line e₁.b e₁.y*pc e₂.b=0 := by
    simp only [line,r.first.side,r.second.side,map_mul];ring
  have n : factor e₁ e₂ J U₀≠0:=by
    intro a;apply factor_nonzero r.apart J U₀;rw [a,map_zero]
  rw [b] at h
  rw [(mul_eq_zero.mp h).resolve_left n] at p
  exact p

lemma drift_d : ∃ K, Read (drift X Y).d K ∧ Ray K 1 U₀ := by
  obtain ⟨K,p,h⟩:=r.solve_right r.left.v r.right.v
  have b : line e₁.a e₁.x*pc e₂.b-pc e₁.b*line e₂.a e₂.x=
      pc (orient e₁ e₂)*line 1 J:=by
    simp only [orient,line,r.first.shift,r.second.shift,map_add,map_mul,map_one,map_sub];ring
  rw [b] at h
  refine ⟨K,p,?_⟩
  apply r.cancel
  have z:line 1 J≠0:=by simpa [line] using ray_unit J
  apply mul_left_cancel₀ z
  simp only [factor,line,map_one] at h ⊢
  linear_combination h

lemma drift_b : All (drift X Y).b := by
  obtain ⟨_,p,_⟩:=r.solve_right r.left.u r.right.u
  exact p.all

end Chart

end Quay
