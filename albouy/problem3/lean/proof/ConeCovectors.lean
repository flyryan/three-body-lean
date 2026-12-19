import ConeTransverse

/-! The cone tests force the Cartesian covector to be a common
combination of the differentials of angular momentum and T. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K E : Type} [Field R] [Field K] [CharZero K] [Field E]
    {M : System R K} {G : Poly K} {ψ : Poly K →+* E}

def ConePoint (M : System R K) (ψ : Poly K →+* E) :=
  ∀ p, ψ p=0 ↔ cut M.kin p=0

namespace ConePoint
omit [CharZero K] in
lemma eq (i : M.ConePoint ψ) {p q} (h : cut M.kin p=cut M.kin q) : ψ p=ψ q := by
  rw [←sub_eq_zero,←map_sub,i,map_sub,h,sub_self]
omit [CharZero K] in
lemma cross (i : M.ConePoint ψ) :
    det2 (ψ ∘ M.vel .x) (ψ ∘ M.vel .y)≠0 := by
  have v := (i _).not.mpr (M.gram_cut .x)
  rw [det2,map_sub,map_mul,map_pow,map_dot,map_dot,map_dot] at v
  exact v

lemma beta (i : M.ConePoint ψ) (t : Prime M.kin) (e) :
    (ψ ∘ M.vel e) ⋆₃ (ψ ∘ M.vel e)≠0 := by
  rw [←map_dot];exact (i _).not.mpr (M.beta_cut t.ne_zero e)

lemma tri (i : M.ConePoint ψ) (t : Prime M.kin) (e) :
    ((ψ ∘ M.vel e) ×₃ (ψ ∘ M.vel e.other)) ⋆₃ (ψ ∘ M.q e)≠0 := by
  rw [←map_cross,←map_dot]
  exact (i _).not.mpr (M.triple_cut t.ne_zero e)

lemma translated (i : M.ConePoint ψ) (t : Prime M.kin) (s : ∀ e, M.ConeTest G e) :
    ∃ Λ : V E, ∀ e, ψ ∘ M.gradQ e G=(ψ ∘ M.vel e) ×₃ Λ := by
  have a (e) := (i _).mpr (s e).1
  have b := (i _).mpr (show cut M.kin (M.Q .x (M.vel .y) G+M.Q .y (M.vel .x) G)=0 by
    rw [map_add,M.polar_cut (fun e => (s e).1)])
  simp only [shear,M.Q_dot,map_dot] at a
  simp only [map_add,M.Q_dot,map_dot] at b
  obtain ⟨Λ,p,q⟩ := angular_covector (i.beta t .x) i.cross (a .x) (a .y) b
  refine ⟨Λ,?_⟩
  intro e
  cases e
  · exact p
  · exact q
  · rw [M.gradQ_sum,M.vz,map_addv,map_addv,p,q,sum_cross]

lemma isolated (i : M.ConePoint ψ) (t : Prime M.kin) (s : ∀ e, M.ConeTest G e) {Λ : V E}
    (p : ∀ e, ψ ∘ M.gradQ e G=(ψ ∘ M.vel e) ×₃ Λ) (e) :
    ∃ k : E, ψ ∘ M.gradV e G=Λ ×₃ (ψ ∘ M.q e)+k • (ψ ∘ M.vel e) := by
  have f := (i _).mpr (M.transverse_cone t s e)
  have g := i.eq (M.direction_cone t s e e.other)
  rw [oblique,map_sub,sub_eq_zero] at f
  simp only [tilt,slant,W,M.V_dot,M.Q_dot,map_mul,map_sub,map_dot,p] at f g
  exact parallel (i.tri t e) (i.beta t e) f g

theorem covectors (i : M.ConePoint ψ) (t : Prime M.kin) (s : ∀ e, M.ConeTest G e) :
    ∃ (Λ : V E) (k : E),
      (∀ e, ψ ∘ M.gradQ e G=(ψ ∘ M.vel e) ×₃ Λ) ∧
      ∀ e, ψ ∘ M.gradV e G=Λ ×₃ (ψ ∘ M.q e)+k • (ψ ∘ M.vel e) := by
  obtain ⟨Λ,p⟩ := i.translated t s
  obtain ⟨r,a⟩ := i.isolated t s p .x
  obtain ⟨u,b⟩ := i.isolated t s p .y
  obtain ⟨w,c⟩ := i.isolated t s p .z
  have g := c
  rw [M.gradV_sum,M.qz,M.vz,map_addv,map_addv,map_addv] at g
  obtain ⟨rfl,rfl⟩ := parallel_sum i.cross a b g
  refine ⟨Λ,u,p,?_⟩
  intro e
  cases e
  · exact a
  · exact b
  · exact c

#print axioms covectors
end ConePoint
end
end Three.System
