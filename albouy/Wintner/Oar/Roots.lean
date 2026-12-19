module

public import Oar.Face
public import Oar.Distinct

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}


def rootTag (k : ℝ) : Profile := (-k,k^2)

theorem axial {r k : ℝ} (h : k≠0) (d : (1+2*g.1*r+g.2*r^2)=0) (e : r=k⁻¹)
    (w : g.1^2≤g.2) : g=rootTag k := by
  subst r
  field_simp at d
  have l : g.1 = -k := by nlinarith [sq_nonneg (k+g.1)]
  rw [l] at d
  exact Prod.ext l (show g.2=k^2 by nlinarith)

theorem at_root (h : k≠0) :
    aeval ((k:ℂ)⁻¹) (Horizon.curve (rootTag k))=0 := by
  simp only [Horizon.curve,rootTag,map_add,map_mul,map_one,map_ofNat,aeval_C,aeval_X,map_pow,
    algR,Complex.ofReal_neg]
  have t : (k:ℂ)≠0 := by exact_mod_cast h
  field_simp; ring

lemma only_root (h : k≠0) (d : aeval ((k:ℂ)⁻¹) (Horizon.curve g)=0)
    (w : g.1^2≤g.2) : g=rootTag k := by
  refine axial h ?_ (rfl : k⁻¹=k⁻¹) w
  simp only [Horizon.curve,map_add,map_mul,map_one,map_ofNat,aeval_C,aeval_X,map_pow,algR] at d
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_zero] using d

namespace Mode
variable (p : Mode m u b L x y z k a c)
include p

lemma private_root (g : Profile) (h : g ∈ bins m u)
    (l : aeval ((k:ℂ)⁻¹) (Horizon.curve g)=0) : g=rootTag k := by
  apply only_root p.level_rate.1.ne l
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
  change (tag m u i j).1^2≤(tag m u i j).2
  rcases eq_or_ne j i with rfl|t
  · simp [tag,profile]
  have d := p.separation p.pitch.disjoint i j
  have f := pow_pos (pow_pos (len_pos (sub_ne_zero.mpr (p.pitch.disjoint j i t))) 2) 2
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right f).mp ((sq_nonneg _).trans d.ge))

end Mode

end Oar
