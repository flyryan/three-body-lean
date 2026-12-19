import ConePulse

/-! A version of the quadratic line argument which works on an
arbitrary commutative ring embedded in a field, including a cone. -/
namespace Three
noncomputable section
variable {A E : Type} [CommRing A] [Field E] {D : A → A}
    {φ : A →+* E} {J : Jet E} {x u : V A} {W p : A}

def atEmbedding (d : Law D) (i : Function.Injective φ) : Jet E :=
  descend (φ:=φ) (D:=φ ∘ D) (d.post φ) (by
    intro a e
    rw [(map_eq_zero_iff φ i).mp e,Function.comp_apply,d.zero,map_zero])

lemma atEmbedding_values (d : Law D) (i : Function.Injective φ) (a) :
    (atEmbedding d i).atPair (φ a) (φ (D a)) := ⟨a,rfl,rfl⟩

lemma Projected.rep {K : Type} [Field K] {π : Poly K →+* A} {Y : Poly K → Poly K}
    (l : Projected π Y D) (i : Function.Injective φ) :
    Represents Y (φ.comp π) (atEmbedding l.law i) := by
  intro f
  have v := atEmbedding_values l.law i (π f)
  rw [l.agree] at v
  exact v

open Polynomial
theorem Pulse.at_domain [CharZero E] [IsAlgClosed E] (d : Law D)
    (r : ∀ a, J.atPair (φ a) (φ (D a))) (inj : Function.Injective φ)
    (dx : D ∘ x=u) (du : D ∘ u=0) (good : Good (φ ∘ x) (φ ∘ u))
    (e : Pulse D (x ⋆₃ x) (x ⋆₃ u) W p) (ip : φ p∈J.ratios)
    (idp : φ (D (D p))∈J.ratios) (degree : D (D (D W))=0) :
    D (D W)=0 ∧ D (D p)=0 := by
  have fixed {a} (h : D a=0) : J.atPair (φ a) 0 := by simpa only [h,map_zero] using r a
  have vx : J.vec (φ ∘ x) (φ ∘ u) := by
    rw [←dx]
    exact fun i => r (x i)
  have vu : J.vec (φ ∘ u) 0 := fun i => fixed (congrFun du i)
  have q := qmem J vx vu
  have low : D (D W)=0 := by
    apply (map_eq_zero_iff φ inj).mp
    refine J.no_second _ q (natDegree_quadratic good.2.1) ip (r p) ?_
      (r W) (r (D W)) (fixed degree)
    have a := congrArg φ (show _ - _ = W from e)
    rw [map_sub,map_mul,map_mul,map_dot,map_dot] at a
    rw [qzero]
    have h (b c : V E) : (derivative (qline b c)).eval 0=2*(b ⋆₃ c) := by
      simp [qline,derivative_pow]
    rw [h]
    linear_combination 2*a
  refine ⟨low,?_⟩
  have c := fixed (e.square d dx du low)
  rw [map_mul,map_mul,map_mul,map_dot] at c
  have nz : (φ ∘ x) ⋆₃ (φ ∘ x)≠0 := good.1
  have m : (φ ∘ x) ⋆₃ (φ ∘ x)∈J.ratios := qzero (φ ∘ x) (φ ∘ u) ▸ J.line_ratio q
  exact (map_eq_zero_iff φ inj).mp
    ((mul_eq_zero.mp (J.constant_square good q (J.ratios.mul_mem m idp) c)).resolve_left nz)

#print axioms Pulse.at_domain
end
end Three
