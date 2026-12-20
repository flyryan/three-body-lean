module

public import Reed.Transverse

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
variable {f₀:ℝ→V ℝ}
lemma exact_slope (p:Look c z w f₀ f Z W N A) :
    ∃ α,Ray α (2/3) (Skiff.slope c Z A / lead c) ∧ Read (Quay.radial (twig c z w f Z W N)) α ∧
      Read (bind c z) (pc (1/2)*α^2) := by
  have a:=p.toBinary.stretch
  have b:=a.mul p.line_read
  rw [mul_one] at b
  have n:cc (pc (lead c)+pc (Skiff.slope c Z A)*px)≠0:=by simpa using (lead_pos p.mass).ne'
  obtain ⟨R,t,e⟩:=Quay.solve b n p.velocity p.position
  obtain ⟨L,y,w⟩:=Quay.solve (a.pow 2) (by rw [map_pow];exact pow_ne_zero _ n)
    (Brine.fixed c) (pulse p.toDuo)
  rw [density p.mass n e w] at y
  exact ⟨R,root_cast (lead_pos p.mass) (by unfold lead;ring) e,t,y⟩


open Quay

theorem cancel {X Y Z:Path} {e₁ e₂:Stern.Edge} {J x:ℝ} {A:ps}
    (r:Chart X Y e₁ e₂ J J 0) (d:Joined X Y Z) (l:Term Z e₁ e₂ J)
    (j:Branch (circle J) (denom (circle J)) (Reed.factor J))
    (ar:Ray A (2/3) x) (a:Read (radial Z) A) (e:Read Z.R (pc (1/2)*A^2))
    (y:Read (rate X Y).c 0) (n:x≠J) :
    e₁.weight*e₁.a+e₂.weight*e₂.a=0:=by
  obtain ⟨B,u,br⟩:=r.drift_a
  obtain ⟨C,v,cr⟩:=r.drift_d
  obtain ⟨p,q,t⟩:=r.rate_basis
  obtain ⟨R,h⟩:=p.read
  have f:=front_read u r.drift_b l.tilt
  have k:=front_read h q l.tilt
  have i₀ : Station (drift X Y) (rate X Y) Z A B C (wave J e₁ e₂) 0 x J J :=
    ⟨ar,br,cr,a,f,rear_read v r.drift_b l.tilt,e,twist_read r.drift_c v.all f.all l.tilt,
      r.drift_b,l.lower,k.all,l.spin,l.top,twist_read y t k.all l.tilt⟩
  obtain ⟨P,K,m⟩:=i₀.system (d.bent i₀.apart) d.toFrame.moves
  obtain ⟨s,b⟩:=wave_test r.first r.second j
  rw [←s]
  exact response m ar br cr (by simp) b n

end Reed
