module

public import Sill.Orbit
public import Loom.Resolve
public import Wake.Answer

@[expose] public section
noncomputable section
namespace Sill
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
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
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
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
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
variable {s : ℝ}
variable {τ : Equiv.Perm ι}
local notation "DX" => skew τ 1 (angle b x)
local notation "DY" => skew τ (-1) (angle b y)
lemma distinct_for (d : coordinates x y z) (c : ∀ i j,(u i-u j) ⬝ᵥ z=0)
    (f : Comb (angle u x) (angle u y) (angle (force m u) x) a 0)
    (p : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k)
    (g : Independent m u) : a≠k := by
  rintro rfl
  apply g
  refine ⟨a,fun i j=>?_⟩
  have v : (force m u j-force m u i) ⬝ᵥ z=0 := by
    simp only [sub_dotProduct,force,sum_dotProduct,smul_dotProduct,c,smul_zero,Finset.sum_const_zero,sub_self]
  have l := d (force m u j-force m u i) v
  have h := d (u j-u i) (c j i)
  have w := f j i
  have t := p j i
  simp only [angle,zero_mul,zero_add,add_zero,sub_dotProduct] at l h w t
  rw [l,w,t]
  rw [h,smul_add,smul_smul,smul_smul]



structure Left (m : ι→ℝ) (u b : Row ι ℝ) (L : Grid ι) (x y z : V ℝ) (k a : ℝ) : Prop where
  deck : Deck m u b L x y z k a
  quiet : Quiet m u y
  horiz : resolves m u L x
  outside : ¬L.Holds (angle b x)
  inside : L.Holds (angle b y)

theorem failure {G : ℝ} (N : 4<Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (d : Independent (fun i=>G*m i) u)
    (f : ¬Oar.Symmetry m I q v) :
    ∃ b L x y z k a, Left (fun i=>G*m i) u b L x y z k a ∧
      Gives (fun i=>G*m i) q u b := by
  have N' : 3<Fintype.card ι := by omega
  have t : Wake.Exceptional (fun i=>G*m i) q u :=
    by_contra fun c=>f (Wake.symmetry N' hG hm s e np c)
  obtain ⟨r,x,y,z,a,k,n,c,g,u₀,_,b₁,b₂,_,l,j,h,h₁⟩ := t.resolve_left fun w=>w.2 d
  obtain ⟨b,hb⟩ := s.constant
  have t : aligned u b y z := fun i j => tendsto_nhds_unique (Sail.limiting hb c i j) (l i j)
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card ι)
  obtain ⟨_,_,t₁⟩ := Sail.pivot r g c o
  obtain ⟨f₁,f₂⟩ := Beam.own t₁
  let L := Beam.frame t₁
  have p : Deck (fun i=>G*m i) u b L x y z k a :=
    ⟨s.run.mass,s.away,g,c,f₁,f₂,t₁,j,h,t,u₀,b₁,b₂,n,distinct_for g c j h d⟩
  have H : resolves (fun i=>G*m i) u L x := by
    intro h w t
    by_contra un
    obtain ⟨τ,a⟩ := reflect p N h₁ (force_bands p s hb e h₁ t w) un
    have b := symmetry p a s hb e h₁ t w rfl un
    apply f
    refine ⟨τ,a.move,a.rev,fun i=>mul_left_cancel₀ hG.ne' (a.mass i),
      .inr ⟨x,false,p.norm,b⟩,?_⟩
    intro t h i j
    constructor
    · rw [(b t h).1 i j,move_length]
    · rw [(b t h).2 i j,move_length]
  refine ⟨b,L,x,y,z,k,a,⟨p,h₁,H,?_,held p s hb e⟩,hb⟩
  intro v
  have V : angle (L.res b) x=0 := funext fun i=>(L.drop b i x).trans (v i)
  have W : L.Holds (angle (L.res b) x) := by rw [V]; intro i; simp [Grid.err]
  obtain ⟨τ,z,a,b,c⟩ := ((Chords.local_iff s.run hG N' np).mp (Loom.erase p s hb e H W)).symmetry hm
  apply f
  refine ⟨τ,?_,a,b,.inl (fun t h=>⟨(c t h).1,(c t h).2.1⟩),
    fun t h i j=>⟨(c t h).2.2 i j,(c t h).2.1.lengths i j⟩⟩
  by_contra! t
  exact z (Equiv.ext t)

end Sill
