module

public import Bank.Match
public import Keel.Newton

@[expose] public section
noncomputable section
namespace Bank
open Set Filter Topology Polynomial

open Four hiding gap
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide hiding link
open Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
local notation "AX" => site m u x
local notation "AY" => site m u y
local notation "UX" => angle u x
local notation "UY" => angle u y
variable {τ : Equiv.Perm ι}
open Sill
variable {ρ β γ η : ℝ}
variable {E F₀ F₁ F₂ G₀ H₀ : ι→ps} {M : ι→ι→ps}
variable {n₀ n₁ : ℕ}
local notation "op" => Pier.D
local notation "R₀" => Pier.ray
variable {A₁ A₂ B₁ B₂ C₁ : ι→bk}
variable {P₀ B₀ : ι→bk} {j : ι}
variable {f₁ f₂ f₃ : ps} {ν₁ ν₂ : Profile→ℝ}
variable {r₀ : Profile→ps}
variable {r₁ r₂ : ℝ}
local notation "TY" => (Z+β • AY)

lemma central (π : Label ≃ ι) {τ : Equiv.Perm Label}
    (h : Chords.Central τ (m ∘ π) (u ∘ π)) :
    Chords.Central (π.symm.trans (τ.trans π)) m u := by
  have a : Chords.center (m ∘ π) (u ∘ π) = Chords.center m u := by
    unfold Chords.center
    simp only [Function.comp_apply]
    rw [π.sum_comp m,π.sum_comp (fun i=>m i • u i)]
  intro i
  simpa only [a,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using h (π.symm i)

theorem four {G : ℝ} (π : Label ≃ ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (d : Independent (fun i=>G*m i) u) :
    Oar.Symmetry m I q v := by
  have p : ¬Plane I (fun t=>q t ∘ π) := by
    rintro ⟨z,c,g⟩
    exact np ⟨z,c,fun t ht i j=>by simpa using g t ht (π.symm i) (π.symm j)⟩
  have w : Independent ((fun i=>G*m i) ∘ π) (u ∘ π) := by
    unfold Independent
    rw [Oar.reorder]
    rintro ⟨r,l⟩
    exact d ⟨r,fun i j=>by simpa using l (π.symm i) (π.symm j)⟩
  have r := Oar.transfer π s
  have a (t : ℝ) (ht : t∈I) (i : Label) :=
    hasDerivAt_pi.mp (r.run.second t ht) i
  simp only [show (fun i=>G*m i) ∘ π = (fun j=>G*(m ∘ π) j) from rfl,
    Four.acceleration_formula] at a
  obtain ⟨_,τ,⟨i,t⟩,rev,mm,z,l⟩ := Keel.moving_plane (m:=m ∘ π) hG
    (fun j=>hm (π j)) r.run.open_time r.run.interval r.run.apart r.run.first a
    r.late r.away r.limit (e.mono fun _ b=>b.slice π) p w
  refine ⟨π.symm.trans (τ.trans π),⟨π i,by simpa using t⟩,?_,?_,?_,?_⟩
  · intro j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rw [rev _,Equiv.apply_symm_apply]
  · intro j
    simpa only [Equiv.trans_apply,Function.comp_apply,Equiv.apply_symm_apply] using mm (π.symm j)
  · rcases z with f|⟨x,b,h,f⟩
    · exact .inl fun t ht=>⟨central π (f t ht).1,central π (f t ht).2⟩
    · exact .inr ⟨x,b,h,fun t ht=>⟨Oar.return_link π (f t ht).1,Oar.return_link π (f t ht).2⟩⟩
  intro t ht i j
  simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using
    l t ht (π.symm i) (π.symm j)

end Bank
