module

public import ThreeBody.TiltDisplacement

/-! # First-order limits with independently varying observation times -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

/-- The value and coefficient at zero along a family. This needs no
differentiability of the family or its choice of observation times. -/
structure Expansion (L : Filter ι) (ε f : ι → ℝ) (a b : ℝ) : Prop where
  value : Tendsto f L (𝓝 a)
  coefficient : Tendsto (fun i => (f i - a) / ε i) L (𝓝 b)

namespace Expansion
variable {ε f g : ι → ℝ}

lemma const (a : ℝ) : Expansion L ε (fun _ => a) a 0 :=
  ⟨tendsto_const_nhds,by simp; exact tendsto_const_nhds⟩

lemma perturb (he : Tendsto ε L (𝓝 0)) (hp : ∀ i, 0 < ε i) (hf : Tendsto f L (𝓝 a)) :
    Expansion L ε (fun i => ε i * f i) 0 a := by
  have hh := he.mul hf
  rw [zero_mul] at hh
  refine ⟨hh,hf.congr ?_⟩
  intro i
  rw [sub_zero,mul_div_cancel_left₀ _ (hp i).ne']

lemma add (hf : Expansion L ε f a b) (hg : Expansion L ε g c d) :
    Expansion L ε (fun i => f i + g i) (a+c) (b+d) := by
  refine ⟨hf.value.add hg.value,(hf.coefficient.add hg.coefficient).congr ?_⟩
  intro i
  ring

lemma mul (hf : Expansion L ε f a b) (hg : Expansion L ε g c d) :
    Expansion L ε (fun i => f i * g i) (a*c) (b*c+a*d) := by
  refine ⟨hf.value.mul hg.value,
    ((hf.coefficient.mul hg.value).add (hg.coefficient.const_mul a)).congr ?_⟩
  intro i
  ring

lemma div (hf : Expansion L ε f a b) (hg : Expansion L ε g c d) (hc : c ≠ 0) :
    Expansion L ε (fun i => f i / g i) (a/c) ((b*c-a*d)/(c*c)) := by
  have hh := ((hf.coefficient.mul_const c).sub (hg.coefficient.const_mul a)).div
    (hg.value.mul_const c) (mul_ne_zero hc hc)
  refine ⟨hf.value.div hg.value hc,hh.congr' ?_⟩
  filter_upwards [hg.value.eventually_ne hc] with i hi
  simp only [Pi.div_apply]
  rw [div_eq_mul_inv _ (ε i),div_eq_mul_inv _ (ε i),div_eq_mul_inv _ (ε i)]
  field_simp
  ring

lemma sq (hf : Expansion L ε f a b) : Expansion L ε (fun i => f i^2) (a^2) (2*a*b) := by
  simp only [pow_two,show 2*a*b = b*a+a*b by ring]
  exact hf.mul hf

lemma cube (hf : Expansion L ε f a b) : Expansion L ε (fun i => f i^3) (a^3) (3*a^2*b) := by
  simp only [pow_succ _ 2,show 3*a^2*b = 2*a*b*a+a^2*b by ring]
  exact hf.sq.mul hf

lemma of_sq (hf : Tendsto f L (𝓝 1)) (hs : Expansion L ε (fun i => f i^2) 1 (2*b)) :
    Expansion L ε f 1 b := by
  have hh := hs.coefficient.div (hf.add_const 1) (by norm_num)
  rw [show 2*b/(1+1) = b by ring] at hh
  refine ⟨hf,hh.congr' ?_⟩
  filter_upwards [(hf.add_const 1).eventually_ne (by norm_num : (1:ℝ)+1 ≠ 0)] with i hi
  simp only [Pi.div_apply]
  rw [show f i ^2 - 1 = (f i+1)*(f i-1) by ring,mul_div_assoc,mul_div_cancel_left₀ _ hi]

end Expansion

end Far

end ThreeBody.Release
