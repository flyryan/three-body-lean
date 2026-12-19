module

public import Bank.Ledger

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

def Rate (m : ι→ℝ) (u : Row ι ℝ) (X : ι→ℝ) (f : Profile→ℝ) :=
  ∀ g∈bins m u,∀ i, flow m (stripe m u g) X i=f g*X i

lemma rates (d : Left m u b L x y z k a) : ∃ ν₁ ν₂,Rate m u AX ν₁ ∧ Rate m u AY ν₂ := by
  have w (g : Profile) : ∃ l r,g∈bins m u→
      (∀ i,flow m (stripe m u g) AX i=l*AX i) ∧
      (∀ i,flow m (stripe m u g) AY i=r*AY i) := by
    by_cases h : g∈bins m u
    · obtain ⟨l,e⟩ := parallel_x d h
      obtain ⟨r,f⟩ := parallel_y d h
      exact ⟨l,r,fun _=>⟨e,f⟩⟩
    exact ⟨0,0,fun i=>(h i).elim⟩
  choose l r t using w
  exact ⟨l,r,fun g hg=>(t g hg).1,fun g hg=>(t g hg).2⟩

lemma mask (m : ι→ℝ) (u : Row ι ℝ) (g : Profile) :
    ∀ i j,tag m u i j ≠ g → stripe m u g i j=0 :=
  fun i j e=>by simp [stripe,e]

lemma nus (m : ι→ℝ) (u : Row ι ℝ) (x y : V ℝ) (g : Profile) :
    ∀ i j,tag m u i j ≠ g → Loom.N m u x y g i j=0 :=
  fun i j e=>by simp [Loom.N,e]

lemma Rate.value (e : Rate m u X ν₁) (w : g∈bins m u) :
    Yields m u g (prodR (stripe m u g) X) (pc (ν₁ g) • liftR X) := by
  apply (yields_base (mask _ _ _) X).congr
  · exact fun _ _ _=>rfl
  funext i
  simp only [liftR,e g w i,map_mul,Pi.smul_apply,smul_eq_mul]

lemma sum_basis (m : ι→ℝ) (u : Row ι ℝ) (M : ι→ι→ps) (E : ι→ps)
    (X : ι→ℝ) (f : Profile→ps)
    (j : ∀ g∈bins m u, Yields m u g (edgeR M E) (f g • liftR X)) :
    drive m M E=(∑ g∈bins m u,f g) • liftR X := by
  rw [yield_all m u M E _ j,sum_smul]

lemma base_value (l : Field m u b x y z k a P₀ B₀ C K)
    (w : Rate m u X ν₁) (v : Wave X E f) :
    drive m (kernelR K 0) E=
      (f * ∑ g∈bins m u,invr g^3*pc (ν₁ g)) • liftR X := by
  rw [mul_sum]
  apply sum_basis
  intro g h
  apply ((w.value h).times (f * invr g^3)).congr
  · intro i j a
    simp only [edgeR,kernelR,show ∀ t : bk, t^3=t*t*t by intro t;ring,prod0,l.start,
      Pi.smul_apply,smul_eq_mul,v j i,prodR,a,stripe,stone,↓reduceIte,map_mul,map_pow]
    ring
  rw [smul_smul,mul_assoc]

lemma drive_plus (m : ι→ℝ) (M : ι→ι→ps) (F E : ι→ps) :
    drive m M (F+E)=drive m M F+drive m M E := by
  funext i
  simp only [drive,sheet,Pi.add_apply,←sum_add_distrib]
  exact sum_congr rfl fun _ _=>by ring

lemma drive_wave (m : ι→ℝ) (M : ι→ι→ps) (w : Wave X E f) :
    drive m M E=f • drive m M (liftR X) := by
  funext i
  simp only [drive,sheet,w _ _,Pi.smul_apply,smul_eq_mul,mul_sum,liftR,map_sub]
  exact sum_congr rfl fun _ _=>by ring

end Bank
