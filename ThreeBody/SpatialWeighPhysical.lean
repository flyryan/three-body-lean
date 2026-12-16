module

public import ThreeBody.SpatialWeighTriangle

/-! # Which six numbers can come from a release at rest? -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


variable {r α β : List3} {G : ℝ}

theorem decode_injective (hr : Admissible r) : Function.Injective (decode r) := by
  intro p q h
  simp only [decode,Prod.mk.injEq] at h
  have hs := hr.area
  have hw := hr.weight
  have hp := solve_injective _ _ _ hs hw h.2.2 h.1 h.2.1
  rw [area_cycle] at hs
  rw [rotate] at hw
  have hq := solve_injective _ _ _ hs hw h.1 h.2.1 h.2.2
  rw [area_cycle] at hs
  rw [rotate] at hw
  have hu := solve_injective _ _ _ hs hw h.2.1 h.2.2 h.1
  exact Prod.ext hp (Prod.ext hq hu)

theorem release_injective (hr : Admissible r) : Function.Injective (release r) := by
  intro p q h
  have he := decode_injective hr h
  simpa only [Prod.ext_iff,mul_right_inj' hr.1.1.ne',mul_right_inj' hr.1.2.1.ne',
    mul_right_inj' hr.1.2.2.ne'] using he

def Fits (M : Masses) (r α : List3) :=
  ∃ P D f, MaximalFlight M P 0 D f ∧ distances P = r ∧ Acceleration f = α

theorem compatible (hr : Admissible r) :
    Fits M r α ↔ release r α = Parameters M := by
  constructor
  · rintro ⟨P,D,f,H,hp,hα⟩
    obtain ⟨hs,hn⟩ := hr.geometry hp
    rw [←hp,←hα]
    exact six_formula H hs hn
  intro he
  obtain ⟨P,hp⟩ := hr.triangle
  obtain ⟨hs,hn⟩ := hr.geometry hp
  obtain ⟨D,f,H⟩ := spatial M P 0 hs.ordinary
  have hf := six_formula H hs hn
  rw [hp] at hf
  exact ⟨P,D,f,H,hp,release_injective hr (hf.trans he.symm)⟩

lemma Parameters.positive (M : Masses) : Positive (Parameters M) :=
  ⟨mul_pos M.grav M.h₁,mul_pos M.grav M.h₂,mul_pos M.grav M.h₃⟩

def masses (G : ℝ) (p : List3) (hg : 0 < G) (h : Positive p) : Masses :=
  ⟨p.1/G,p.2.1/G,p.2.2/G,G,div_pos h.1 hg,div_pos h.2.1 hg,div_pos h.2.2 hg,hg⟩

lemma calibrated (hg : 0 < G) (h : Positive α) :
    Parameters (masses G α hg h) = α := by
  simp only [Parameters,masses,mul_div_cancel₀ _ hg.ne']

/-- A complete feasibility and mass test for exact rest data. -/
theorem possible (hr : Admissible r) (hg : 0 < G) :
    (∃! M : Masses, M.G=G ∧ Fits M r α) ↔ Positive (release r α) := by
  constructor
  · rintro ⟨M,⟨_,h⟩,_⟩
    rw [(compatible hr).mp h]
    exact Parameters.positive M
  intro h
  have hc := calibrated hg h
  refine ⟨masses G _ hg h,⟨rfl,(compatible hr).mpr hc.symm⟩,?_⟩
  rintro N ⟨hn,hf⟩
  exact mass_eq hn (((compatible hr).mp hf).symm.trans hc.symm)

end ThreeBody.Space.Weighing
