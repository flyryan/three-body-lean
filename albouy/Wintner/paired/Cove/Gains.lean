module

public import Cove.Weight

@[expose] public section
noncomputable section
namespace Cove
open Set Filter Topology Brine Horizon Jetty Quay Moor Dune
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "hh" => (pc (1/2:ℝ))
variable {a b c h j k u M S t:ℝ} {e f:Stern.Edge} {X Y Z:Quay.Path}
variable {A B C F H P Q U V L R α β γ σ χ κ τ:ps} {n:ℕ}
namespace Weight
lemma along_line (p:Stern.Stretch j j 0 e):Weight (along e) j:=by
  rw [along,p.shift,zero_mul,add_zero,Reed.line_scale]
  exact (linear j).scale _
lemma side_line (p:Stern.Stretch j j 0 e):Weight (side e) j:=by
  rw [side,p.side,Reed.line_scale]
  exact (linear j).scale _
lemma reciprocal (p:Stern.Stretch j j 0 e) (q:Safe e):Weight (beta e) (-j):=by
  unfold Safe at q
  rw [Reed.path_eq p] at q
  obtain ⟨w,v⟩:=Reed.ray_coeff (Reed.cubic q)
  rw [beta,Reed.path_eq p]
  apply Weight.scale
  change dc (Reed.factor j)= -j*cc (Reed.factor j)
  rw [w,v]
lemma swell_line (p:Stern.Stretch j j 0 e) (q:Safe e) :
    Weight (swell (beta e) (along e) (side e)) (-4*j):=by
  have b:=reciprocal p q
  have y:Weight (beta e * along e) 0:=b.mul (along_line p) (by ring)
  have x:Weight (15*(beta e * along e)^2-3) 0:=by
    have z:=((y.power 2).adjust (k:=0) (by ring)).scale 15
    have w:=constant 3
    simp only [map_ofNat] at z w
    exact z.sub w
  apply Weight.mul (((b.power 5).scale (1/2)).prod (side_line p)) x
  norm_num;ring
lemma plume_line (p:Stern.Stretch j j 0 e) (q:Safe e) :
    Weight (plume (beta e) (along e) (side e)) (-5*j):=by
  have b:=reciprocal p q
  have l:=along_line p
  have x:Weight ((-35:ps)*beta e^4*along e^3+15*beta e^2*along e) (-j):=by
    have z:=((b.power 4).scale (-35)).prod (l.power 3)
    have w:=((b.power 2).scale 15).prod l
    simp only [map_neg,map_ofNat] at z w
    exact (z.adjust (k:=-j) (by norm_num;ring)).add (w.adjust (by norm_num;ring))
  apply Weight.mul (((b.power 5).scale (1/2)).prod (side_line p)) x
  norm_num
lemma T₂_line (p:Stern.Stretch j j 0 e) (q:Safe e) (r:Weight γ (2*h/3)) (a b:ℝ):
    Weight (T₂ a b γ e) (4*h/3-5*j):=by
  have x:=((r.power 2).scale (-(e.m*(a^3+b^3))))
  rw [map_neg] at x
  exact x.mul (plume_line p q) (by norm_num;ring)
lemma E₂_line (p:Stern.Stretch j j 0 e) (q:Safe e) (r:Weight γ (2*h/3)) (a b:ℝ):
    Weight (E₂ a b γ e) (4*h/3-4*j):=by
  exact ((r.power 2).scale (a*b)).mul (swell_line p q) (by norm_num;ring)
end Weight

end Cove
