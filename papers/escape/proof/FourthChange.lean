import Ratios

/-! Coefficient variation and an accompanying similarity. Neither is
assumed to arise from a continuous family of physical parameters. This
is a derivation of the original ring, with its original fixed masses. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry
variable {m : Data} {δ : ℝ → ℝ} {α s : ℝ} {D : Phase → Phase}

def number (m : Data) := m.H*m.S*sc m.divisorScale⁻¹
def coordinateRatio (m : Data) (i) := position i*sc m.gravityScale⁻¹

lemma ratio_rate {x y : ℝ} (d : Law δ) (hy : y≠0) (v : Rate δ α y) (k : δ (x/y)=0) :
    Rate δ α x := by
  have e := prodD d (x/y) y
  rw [k,zero_mul,zero_add,v,mul_left_comm,div_mul_cancel₀ _ hy] at e
  exact e

lemma parameters_of_ratios (d : Law δ) (n : ∀ x∈m.ratios, δ x=0) :
    ∃ α s, m.Parameters δ α s 0 := by
  let a := δ m.m₁ / m.m₁
  let g := δ m.G / m.G
  have h : Rate δ a m.m₁ := (div_mul_cancel₀ _ m.h₁.ne').symm
  exact ⟨a,a+g,d,h,ratio_rate d m.h₁.ne' h (n _ m.ratio_two),
    ratio_rate d m.h₁.ne' h (n _ m.ratio_three),
    (show Rate δ g m.G from (div_mul_cancel₀ _ m.hG.ne').symm).shift (by ring)⟩

namespace Parameters
variable (p : m.Parameters δ α s 0)
include p

lemma gravity : Rate δ s m.gravityScale :=
  (p.grav.prod p.law p.one).shift (by ring)

lemma divisor : Rate δ (3*α+2*s) m.divisorScale :=
  ((p.one.cube p.law).prod p.law (p.gravity.prod p.law p.gravity)).shift (by ring)
end Parameters

namespace Transformation
variable (k : m.Transformation δ α s 0 0 D)
include k

lemma fixed_number : D m.number=0 := by
  have e := k.action.scale (k.param.divisor.inverse k.param.law m.scale_positive.ne')
  have p := k.HS.prod k.law e
  rw [Rate,←map_add,show 3*α+2*(s+2*0)+ -(3*α+2*s)=0 by ring,map_zero,zero_mul] at p
  exact p

lemma fixed_q (i) : D (m.coordinateRatio i)=0 := by
  have zero : (sc ∘ (0:V ℝ))=0 := funext fun _ => map_zero sc
  have h (e) (j) : Rate D (sc s) (edgeP e j) := by
    have r := k.action.moves_q e
    rw [Moves,turn,zero,zero_cross,add_zero] at r
    exact congrFun r j
  have v : Rate D (sc s) (position i) := by
    cases i with
    | inl j => exact h .x j
    | inr j => exact h .y j
  have p := v.prod k.law (k.action.scale (k.param.gravity.inverse k.param.law m.gravity_positive.ne'))
  rw [Rate,←map_add,add_neg_cancel,map_zero,zero_mul] at p
  exact p

lemma fixed_v (i) : D (velocity i)=0 := by
  have zero : (sc ∘ (0:V ℝ))=0 := funext fun _ => map_zero sc
  have h (e) (j) : D (edgeV e j)=0 := by
    have r := k.action.moves_v e
    rw [Moves,turn,map_zero,zero,zero_smul,zero_cross,zero_add] at r
    exact congrFun r j
  cases i with
  | inl j => exact h .x j
  | inr j => exact h .y j

theorem fourth_transverse {J : Ideal Phase} {η} (d : Parameter.Large η δ)
    (a : m.number-sc η∈J) : Transverse D J := by
  intro E _ _ z
  have ηz := z.kills _ a
  rw [z.law.sub,z.fixed _ k.fixed_number,zero_sub,neg_eq_zero] at ηz
  have c : ∀ x, z.z (sc x)=0 := d.determined (z.law.pre sc) ηz
    (fun x u => z.fixed _ (by rw [k.action.real,u,map_zero]))
  apply determined z.law c _ (fun i => z.fixed _ (k.fixed_v i))
  intro i
  have w := z.fixed _ (k.fixed_q i)
  rw [coordinateRatio,z.law.mul,c,mul_zero,add_zero] at w
  exact (mul_eq_zero.mp w).resolve_right
    ((z.φ.comp sc).injective.ne (inv_ne_zero m.gravity_positive.ne') |>.trans_eq (map_zero _))

end Transformation

lemma number_cut {η : ℝ} (t : Transcendental m.ratios η)
    {P J : Ideal Phase} (p : P.IsPrime) (a : m.number-sc η∈J) : m.Cuts 1 P J := by
  obtain ⟨δ,d,n⟩ := Parameter.choose _ t
  obtain ⟨α,s,r⟩ := parameters_of_ratios d.law n
  obtain ⟨D,k⟩ := Transformation.exists_action r 0
  refine .step k.change (k.fourth_transverse d a) a ?_ (.zero _ _)
  rw [k.law.sub,k.fixed_number,k.action.real,d.one,map_one,zero_sub]
  exact fun u => p.one_notMem (P.neg_mem_iff.mp u)

#print axioms number_cut
end
end Three.RealPhase.Data
