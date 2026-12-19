module

public import Lane.Rank
public import Lane.Activity

@[expose] public section
noncomputable section
namespace Lane
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
open Outbound.Example
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {u b : Row ι ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {i j a b₁ c d o l : ι}

namespace Mark
variable (s : Mark ι)


lemma rank (h : ∀ i,0<m i) : Ridge.breakUp m s.velocity := by
  let σ := Beam.pick s.a s.b s.c s.d
  refine ⟨σ,Outbound.Example.X,Y,?_⟩
  have eq (z : Row ι ℝ) :
      tri (Beam.cut σ (Beam.angle s.velocity Outbound.Example.X))
        (Beam.cut σ (Beam.angle s.velocity Y)) (Beam.cut σ (Beam.angle z Outbound.Example.X)) =
      s.X₀ s.d * ((z s.b 0-z s.c 0)+(z s.a 0-z s.c 0)) := by
    obtain ⟨A,B,C,D,_⟩ := s.examples
    norm_num [tri,cross_apply,Matrix.vec3_dotProduct,Beam.cut,Beam.angle,σ,Beam.pick,
      Outbound.Example.X,Y,Matrix.vecHead,Matrix.vecTail,A,B,C,D]
    ring_nf
    exact Or.inl trivial
  rw [eq]
  exact (mul_neg_of_pos_of_neg s.examples.2.2.2.2
    (add_neg (sub_neg.mpr (s.compare h (Or.inr rfl)))
      (sub_neg.mpr (s.compare h (Or.inl rfl))))).ne

end Mark

omit [DecidableEq ι] in
theorem mass_test {G : ℝ} (N : 4<Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i) :
    (∃ T q v u, Separate (fun i=>G*m i) (Ioi T) q v u ∧
      (∀ t∈Ioi T,Beam.leanOn (q t)) ∧ ¬Plane (Ioi T) q ∧ Ridge.breakUp (fun i=>G*m i) u) ↔
    ∃ i j, i≠j ∧ m i=m j := by
  classical
  constructor
  · rintro ⟨T,q,v,u,s,f,h,r⟩
    obtain ⟨τ,_,_,p,⟨i,e⟩,_⟩ := Shadow.half_turn N s ((eventually_gt_atTop T).mono f) h r
    exact ⟨τ i,i,e,mul_left_cancel₀ hG.ne' (p i)⟩
  rintro ⟨i,j,d,e⟩
  obtain ⟨o,t,z⟩ := mark (by omega) d
  have p (i) := mul_pos hG (hm i)
  obtain ⟨T,q,v,s,g⟩ := Outbound.prescribe p o.distinct o.shift
  have a : (fun i=>G*m i) o.a=(fun i=>G*m i) o.b := by simp only [t,z,e]
  have r := s.symmetric g o.c (o.mass (m:=fun i=>G*m i) a) o.both.1 o.both.2
  exact ⟨T,q,v,o.velocity,s,fun t w=>o.flat (r t w).1,o.changing s g,o.rank p⟩

#print axioms mass_test

end Lane
