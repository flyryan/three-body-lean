module

public import Jetty.Eliminate
public import Horizon.Place
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {Ω:Type} [Field Ω] {w v:Profile}
open Polynomial

structure Spot (Ω:Type) [Field Ω] (w:Profile) where
  root : ℂ
  imaginary : root.im≠0
  condition : aeval root (curve w)=0
  branch : Branch w (denom w) (invr w)
  read : Hull →+* Ω
  kernel : ∀ p:Polynomial ℝ,read (embed p)=0 ↔ aeval root p=0

private theorem into_field (D : Type) [CommRing D] [IsDomain D] :
    ∃ K : Type, ∃ _ : Field K, ∃ f:D →+* K, Function.Injective f := by
  let K:=FractionRing D
  exact ⟨K,inferInstance,algebraMap D K, IsFractionRing.injective D K⟩

lemma get_spot (m : mixed w) (b : Branch w (denom w) (invr w)) :
    ∃ Ω : Type, ∃ _ : Field Ω, Nonempty (Spot Ω w) := by
  obtain ⟨z,a,e⟩:=complex_root m
  obtain ⟨J,h,j⟩:=place z
  obtain ⟨K,k,f,i⟩:=into_field (Hull ⧸ J)
  refine ⟨K,k,⟨z,a,e,b,f.comp (Ideal.Quotient.mk J),?_⟩⟩
  intro p
  rw [RingHom.comp_apply, map_eq_zero_iff f i,
    Ideal.Quotient.eq_zero_iff_mem,j]

namespace Spot

def ext (P : Spot Ω w) : ℝ →+* Ω := (P.read.comp embed).comp Polynomial.C
def pt (P : Spot Ω w) := P.read (embed Polynomial.X)

lemma linear (P : Spot Ω w) (a b:ℝ) (l : P.ext a+P.ext b*P.pt=0) :
    a=0 ∧ b=0 := by
  have h : P.read (embed (Polynomial.C a+Polynomial.C b*Polynomial.X))=0 := by
    simp only [map_add,map_mul]
    exact l
  apply vanish_linear P.imaginary
  simpa only [map_add,map_mul,aeval_C,aeval_X,algR] using (P.kernel _).mp h

lemma singular (P : Spot Ω w) : P.read (lifted w)=0 := by
  have h:=(P.kernel _).mpr P.condition
  rw [←lifted_sq P.branch,map_pow] at h
  exact Classical.byContradiction fun v=>pow_ne_zero 2 v h

lemma sole (P : Spot Ω w) (b : Branch v (denom v) (invr v))
    (l : P.read (lifted v)=0) : w=v := by
  apply curve_unique P.imaginary P.condition
  apply (P.kernel _).mp
  rw [←lifted_sq b,map_pow,l,zero_pow (by decide : 2≠0)]

end Spot

end Jetty
