module

public import Quay.Entries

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

lemma rate_basis : All (rate X Y).a ∧ All (rate X Y).b ∧ All (rate X Y).d := by
  obtain ⟨_,p⟩:=r.left.p.read
  obtain ⟨_,q⟩:=r.right.p.read
  obtain ⟨_,i,_⟩:=r.left.q
  obtain ⟨_,j,_⟩:=r.right.q
  exact ⟨(r.solve_left p q).choose_spec.1.all,(r.solve_right p q).choose_spec.1.all,
    (r.solve_right i j).choose_spec.1.all⟩

lemma rate_c : Light (rate X Y).c := by
  obtain ⟨A,p,i⟩:=r.left.q
  obtain ⟨B,q,j⟩:=r.right.q
  obtain ⟨C,w,t⟩:=r.solve_left p q
  obtain ⟨K,_,l⟩:=r.drift_a
  refine ⟨C,w,?_⟩
  have e : pc (orient e₁ e₂)*line 1 J*C=
      pc e₂.b*A-pc e₁.b*B := by
    have u:line 1 U₀≠0:=by simpa [line] using ray_unit U₀
    apply mul_left_cancel₀ u
    simp only [factor,line,r.first.side,r.second.side,map_mul,map_one] at t ⊢
    linear_combination t
  have h:C=pc (orient e₁ e₂)⁻¹*(K*(pc e₂.b*A-pc e₁.b*B)):=by
    apply r.cancel
    rw [←e,←mul_assoc,←map_mul,mul_inv_cancel₀ r.apart,map_one,one_mul]
    have u:line 1 J*K=1:=by simpa only [line,map_one,Ray] using l
    linear_combination -pc (orient e₁ e₂)*C*u
  rw [h]
  exact fun _ _ _ P=> Mild.mul (Regular.fixed _) (Mild.mul (Regular.ray l)
    (Mild.sub (Mild.mul (Regular.fixed _) i) (Mild.mul (Regular.fixed _) j))) P

end Chart

end Quay
