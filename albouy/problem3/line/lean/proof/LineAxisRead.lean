import LineAxisHead

/-! Scalar readings of the two Jacobi vectors and their physical velocities -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Collinear LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot}


def left (g : Mix E) (φ : Phase →+* E) := n φ ⋆₃ X g φ
def right (g : Mix E) (φ : Phase →+* E) := n φ ⋆₃ Y g φ
def speed (g : Mix E) (φ : Phase →+* E) := n φ ⋆₃ U g φ
def rate (g : Mix E) (φ : Phase →+* E) := n φ ⋆₃ W g φ

lemma norm (φ : Phase →+* E) : n φ ⋆₃ n φ = 1 := normalized φ .x

lemma along {v : V E} {s : E} (b : v = s • n φ) : v = (n φ ⋆₃ v) • n φ := by
  rw [b,dot_mul,norm,mul_one]

variable [LinearOrder E] (d : Frame m h φ F g f σ)
include d

lemma Frame.pos_vectors :
    X g φ = left g φ • n φ ∧ Y g φ = right g φ • n φ := by
  obtain ⟨⟨s,o⟩,⟨t,p⟩⟩ := d.same.row
  change Fibre.first φ = s • n φ at o
  change Fibre.second φ = t • n φ at p
  have c : X g φ = (g.a⁻¹*s) • n φ := by rw [X,Mix.L,o,smul_smul]
  refine ⟨along c,along (s := g.b⁻¹*(t-g.c*(g.a⁻¹*s))) ?_⟩
  change g.b⁻¹ • (Fibre.second φ-g.c • X g φ) = _
  rw [c,p,smul_smul,←sub_smul,smul_smul]

lemma Frame.dates : F (left g φ) = speed g φ ∧ F (right g φ) = rate g φ := by
  have c := d.source.rates
  simp only [left,right,speed,rate,dif_dot d.source.law,d.fixed,c.1,c.2,zero_dot,
    zero_add,and_self]

lemma Frame.vel_vectors :
    U g φ = speed g φ • n φ ∧ W g φ = rate g φ • n φ := by
  have c := d.source.rates
  rw [d.pos_vectors.1,d.pos_vectors.2,dif_smul d.source.law,dif_smul d.source.law,d.fixed,
    smul_zero,smul_zero,add_zero,add_zero,d.dates.1,d.dates.2] at c
  exact ⟨c.1.symm,c.2.symm⟩

end
end Three.LineAxis
