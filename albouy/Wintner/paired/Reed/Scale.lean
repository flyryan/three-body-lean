module

public import Reed.Central

@[expose] public section
noncomputable section
namespace Reed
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
def circle (r:ℝ) : Profile := (r,r^2)
def factor (r:ℝ) := invr (circle r)

lemma radial_profile (r:ℝ) (p:X≠0) : profile X (-(r • X))=circle r:=by
  have w:=(dot_pos p).ne'
  simp only [profile,circle,neg_dotProduct,dotProduct_neg,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,neg_neg,Prod.mk.injEq]
  constructor <;> field_simp

lemma line_scale (r b:ℝ) : Jetty.line b (r*b)=pc b*Jetty.line 1 r:=by
  simp only [Jetty.line,map_one,map_mul];ring

lemma square_scale (r:ℝ) (h:Branch (circle r) (denom (circle r)) (factor r)) :
    Jetty.line 1 r*factor r=1:=by
  let D:=Jetty.line 1 r
  have p : D^2=denom (circle r)^2:=by
    rw [h.square]
    simp only [D,Jetty.line,poly,circle,map_one,map_pow]
    ring
  have u:D=denom (circle r):=by
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp p).resolve_right
    intro e
    have z:=congrArg cc e
    rw [map_neg,h.initial,cc_line] at z
    norm_num at z
  change D*factor r=1
  rw [u,h.inverse]

lemma segment (p:Study m I q v u) (a:Radius u r) (z:u j≠u i) :
    Branch (circle (turn m r)) (denom (circle (turn m r))) (factor (turn m r)) ∧
    Read (fun s=> (len (Skiff.gap q i j s))⁻¹)
      (pc (len (u j-u i))⁻¹*factor (turn m r)) := by
  have e:=gap_stroke p i j
  rw [rise_eq a] at e
  have h:=normal_branch e (sub_ne_zero.mpr z)
  rw [radial_profile _ (sub_ne_zero.mpr z)] at h
  exact h

end Reed
