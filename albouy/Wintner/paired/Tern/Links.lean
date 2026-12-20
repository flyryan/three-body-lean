module

public import Tern.Match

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
variable {f₀ : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
lemma form_segment (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A)
    (n:perpendicular N u):
    let e:=stamp m u o j Z W
    Segment (Skiff.gap q i j) (Skiff.gap q o j) (axis (Harbor.edge q o i))
      (scaled (Harbor.edge q o i) Z) Z W (along e) (beta e):=by
  have z:=Dune.split d p r
  have a:=(z.one.inverse r.toView (n _ _) (normal_rise n _ _ _) (m j) z.apart).2
  have b:=(z.two.inverse r.toView (n _ _) (normal_rise n _ _ _) (m j) z.apart).2
  exact segment z r.toView a b

lemma beam_read (h:Look c z w f₀ f Z W N A):
    Bare (pr Z (beam z)) (breadth z) ∧
      Bare (pr W (beam z)) 0 ∧ Bare (pr N (beam z)) 0 := by
  have a:=(pair_clear h).onto Z
  have b:=(pair_clear h).onto W
  have d:=(pair_clear h).onto N
  rw [dotProduct_smul,smul_eq_mul,const_dot,h.toView.line,map_one,mul_one] at a
  rw [dotProduct_smul,smul_eq_mul,const_dot,dotProduct_comm W Z,h.toView.flat,map_zero,mul_zero] at b
  rw [dotProduct_smul,smul_eq_mul,const_dot,h.toView.norm,map_zero,mul_zero] at d
  exact ⟨a,b,d⟩

lemma Flip.reversed (h:Flip a b c e e₁):along e₁=pc c*along e:=by
  rw [h.along_eq,←mul_assoc,←map_mul,←sq,h.sign,map_one,one_mul]

lemma couple (d:Quad u o i j k) (p:Study m I q v u) (r:StudyView m u o i q v Z W N A)
    (n:perpendicular N u)
    (h:Flip (share m o i) (share m i o) c (stamp m u o j Z W) (stamp m u o k Z W))
    (s:Pairing (legLine m u o j q) (legLine m u o k q) Z W N c α β γ σ)
    (z:Steady (axis (Harbor.edge q o i)) Z W N)
    (x:along (stamp m u o j Z W)=α)
    (y:(α^2+β^2)*beta (stamp m u o j Z W)^2=1):
    Match (Skiff.gap q i j) (Skiff.gap q o j) (Skiff.gap q i k) (Skiff.gap q o k)
      (scaled (Harbor.edge q o i) Z) Z W (share m o i) (share m i o) c (m j)
      α β γ σ (beta (stamp m u o j Z W)):=by
  obtain ⟨a₁,b₁⟩:=slips d p r
  obtain ⟨a₂,b₂⟩:=slips d.swap p r
  obtain ⟨i₁,i₂,i₃⟩:=beam_read r
  have u₁:=form_segment d p r n
  have u₂:=form_segment d.swap p r n
  dsimp only at u₁ u₂
  rw [x] at u₁
  rw [h.reversed,x,←h.beta_eq] at u₂
  have w:=shares p.run.mass o i
  rcases h.swap with e|⟨e,l⟩
  · exact Twin.align ⟨r.toView,z,u₁,u₂,y,s.translate a₁ a₂ i₁ i₂ i₃ (by rw [e,one_mul]),
      s.translate b₁ b₂ i₁ i₂ i₃ (by rw [e,one_mul])⟩ w _
  exact Twin.back ⟨r.toView,z,u₁,u₂.rev,y,s.translate a₁ b₂ i₁ i₂ i₃ (by rw [e,l,neg_one_mul]),
    s.translate b₁ a₂ i₁ i₂ i₃ (by rw [e,l,neg_one_mul,neg_neg])⟩ w l _

end Tern
