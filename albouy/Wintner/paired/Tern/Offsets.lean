module

public import Tern.Third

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
lemma const_flow (c:ℝ) (h:Jetty.Flow r₀ r₁) :
    Jetty.Flow (fun s=>c*r₀ s) (fun s=>c*r₁ s) := by
  filter_upwards [h] with s p
  convert p.const_mul c using 1
  ring

lemma difference (a:Read r₀ α) (b:Read r₁ β) (e:α=pc c*β) :
    Read (fun s=>r₀ s-c*r₁ s) 0 := by
  simpa only [e,sub_self] using a.sub ((Brine.fixed c).mul b)

/-- For reflected columns whose coasting accelerations agree, the
first unmatched offset is constant across the logarithmic variable. -/
lemma offsets (a:Bare r₀ α) (b:Bare r₁ β) (a₁:Read y₀ γ) (b₁:Read y₁ σ)
    (z:Read l₀ κ) (w:Read l₃ χ)
    (e:α=pc c*β) (e₁:γ=pc c*σ) (e₂:κ=pc c*χ)
    (h:Jetty.Flow r₀ (fun t=>y₀ t-r₀ t)) (k:Jetty.Flow r₁ (fun t=>y₁ t-r₁ t))
    (m:Jetty.Flow y₀ (fun t=>l₀ t/t^3)) (n:Jetty.Flow y₁ (fun t=>l₃ t/t^3)) :
    ∃ b:ℝ, Zip r₀ (fun s=>c*r₁ s) α (pc b) := by
  have x:=difference a.start b.start e
  have y:=difference a₁ b₁ e₁
  have l:=difference z w e₂
  have i:=fix_third x y l
    ((h.sub (const_flow c k)).congr (by filter_upwards with s;ring))
    ((m.sub (const_flow c n)).congr (by filter_upwards with s;ring))
  rw [row_sub a.all ((Brine.fixed c).mul b.start).all] at i
  exact ⟨_,(Zip.start a ((b.scale c).relabel e.symm)).adjust rfl i⟩

lemma offset_push (p:Zip r₀ (fun t=>c*r₁ t) α β) :
    cc β=cc (row r₀ 3)-c*cc (row r₁ 3) := by
  by_cases h:c=0
  · subst c
    simp only [zero_mul] at p
    rw [←p.diff,constant 0 (by decide),sub_zero,zero_mul,sub_zero]
  have f:All r₁:=by
    refine (((Brine.fixed c⁻¹).mul p.right).congr ?_).all
    filter_upwards with s
    field_simp
  rw [←p.diff,row_scale _ f,map_sub,map_mul,PowerSeries.constantCoeff_C]

end Tern
