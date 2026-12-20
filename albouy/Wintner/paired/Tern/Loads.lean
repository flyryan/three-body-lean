module

public import Tern.Still

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
variable {X₁ X₂ X₃:Quay.Path}
open Dune
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {r μ s : ℝ}
variable {f₀ g : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
namespace Zip

lemma opposite (p:Zip r₀ (signed c r₁) α β) (h:c^2=1) :
    Zip r₁ (signed c r₀) (pc c*α) (-(pc c)*β):=by
  apply ((p.rev.scale c).adjust rfl (mul_neg _ _ |>.trans (neg_mul _ _).symm)).same _ .rfl
  filter_upwards with t
  unfold signed
  rw [←mul_assoc,←sq,h,one_mul]

lemma cross (p:Zip r₀ (signed c r₁) α β) (h:c^2=1)
    (a:Read l γ) :
    Zip (fun t=>l t^3*(r₁ t-r₀ t))
      (signed c (fun t=> -(l t^3*(r₁ t-r₀ t))))
      (γ^3*(pc c*α-α)) (-γ^3*(1+pc c)*β):=by
  have j:=(Zip.diag (a.pow 3)).mul ((p.opposite h).sub p)
  refine (j.adjust rfl (by ring)).same .rfl ?_
  filter_upwards with t
  unfold signed
  ring

lemma acc (p:Zip r₀ (signed c r₁) α β) (h:c^2=1) (z:Zip l₀ (signed c l₃) γ σ)
    (M m:ℝ) :
    Zip (fun t=>m*l₀ t-((M+m)*r₀ t+m*r₁ t))
      (signed c (fun t=>m*l₃ t-((M+m)*r₁ t+m*r₀ t)))
      (pc m*γ-(pc (M+m)*α+pc m*(pc c*α)))
      (pc m*σ-(pc M+(1-pc c)*pc m)*β):=by
  have u:=(z.scale m).sub ((p.scale (M+m)).add ((p.opposite h).scale m))
  refine (u.adjust rfl ?_).same .rfl ?_
  · rw [map_add];ring
  filter_upwards with t
  unfold signed
  ring

lemma constant_offset (u:Zip r₀ (signed c r₁) α β)
    (a₁:Read y₀ γ) (b₁:Read y₁ σ) (e:γ=pc c*σ)
    (v:Zip l₀ (signed c l₃) κ χ)
    (h:Jetty.Flow r₀ (fun t=>y₀ t-r₀ t)) (k:Jetty.Flow r₁ (fun t=>y₁ t-r₁ t))
    (m:Jetty.Flow y₀ (fun t=>l₀ t/t^3)) (n:Jetty.Flow y₁ (fun t=>l₃ t/t^3)) :
    β=pc (cc β):=by
  have w:Read (fun t=>r₀ t-signed c r₁ t) 0:=by simpa only [sub_self] using u.left.sub u.right
  have f:Read (fun t=>l₀ t-signed c l₃ t) 0:=by simpa only [sub_self] using v.left.sub v.right
  have i:=fix_third w (difference a₁ b₁ e) f
    ((h.sub (const_flow c k)).congr (by filter_upwards with s;unfold signed;ring))
    ((m.sub (const_flow c n)).congr (by filter_upwards with s;unfold signed;ring))
  rwa [row_sub u.left.all u.right.all,u.diff] at i

end Zip

end Tern
