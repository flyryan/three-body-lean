import ScaleScalarRing

/-! The force and the derivatives of all observables are defined over the scalar input field. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial
variable {K : Subfield ℝ} {α : Type} {m : Data} {e : Edge} {n : ℕ} {c : Fin n → ℝ}

structure Mass (K : Subfield ℝ) (m : Data) : Prop where
  gravity : m.G ∈ K
  first : m.m₁ ∈ K
  second : m.m₂ ∈ K
  third : m.m₃ ∈ K

theorem Mass.couples (b : Mass K m) (e : Edge) : m.coupling e ∈ K := by
  cases e
  · exact mul_mem (mul_mem b.gravity b.first) b.second
  · exact mul_mem (mul_mem b.gravity b.second) b.third
  · exact mul_mem (mul_mem b.gravity b.first) b.third

theorem Mass.left (b : Mass K m) (e : Edge) : m.cl e ∈ K := by
  cases e
  · exact add_mem (inv_mem b.first) (inv_mem b.second)
  · exact neg_mem (inv_mem b.second)
  · exact inv_mem b.first

theorem Mass.right (b : Mass K m) (e : Edge) : m.cr e ∈ K := by
  cases e
  · exact neg_mem (inv_mem b.second)
  · exact add_mem (inv_mem b.second) (inv_mem b.third)
  · exact inv_mem b.third

theorem pos_mem (K : Subfield ℝ) (e : Edge) (i : Fin 3) : C (edgeQ e i) ∈ phase K := by
  have g (j) : C (Q j) ∈ phase K := phase_var K (.inl j)
  cases e
  · exact g (.inl i)
  · exact g (.inr i)
  · let B := ((phase K).comap (C (σ:=Idx))).comap pos
    have j : X (Sum.inl i) ∈ B := g (.inl i)
    have k : X (Sum.inr i) ∈ B := g (.inr i)
    exact B.add_mem j k

theorem vel_mem (K : Subfield ℝ) (e : Edge) (i : Fin 3) : edgeV e i ∈ phase K := by
  have g (j) : X j ∈ phase K := phase_var K (.inr (.inl j))
  cases e
  · exact g (.inl i)
  · exact g (.inr i)
  · exact add_mem (g (.inl i)) (g (.inr i))

theorem radial_mem (K : Subfield ℝ) (e : Edge) : radial e ∈ phase K := by
  have g (i) : edgeP e i * edgeV e i ∈ phase K := mul_mem (pos_mem K e i) (vel_mem K e i)
  exact mul_mem (inverse_mem K e) (add_mem (add_mem (g 0) (g 1)) (g 2))

theorem Mass.term (b : Mass K m) (e : Edge) (i : Idx) :
    C (m.forceTerm e i) ∈ phase K := by
  have u : C (m.weight e) ∈ phase K := by
    rw [weight,map_mul,map_pow]
    exact mul_mem (phase_const (b.couples e)) (pow_mem (inverse_mem K e) 3)
  cases i with
  | inl i =>
    change C (line (m.cl e)*m.weight e * edgeQ e i) ∈ phase K
    rw [map_mul,map_mul]
    exact mul_mem (mul_mem (phase_const (b.left e)) u) (pos_mem K e i)
  | inr i =>
    change C (line (m.cr e)*m.weight e * edgeQ e i) ∈ phase K
    rw [map_mul,map_mul]
    exact mul_mem (mul_mem (phase_const (b.right e)) u) (pos_mem K e i)

theorem Mass.generator (b : Mass K m) (j : Symbols) :
    m.derivative (symbols j) ∈ phase K := by
  rcases j with i|i|i|i
  · rw [symbols,m.Dq];exact phase_var K (.inr (.inl i))
  · rw [symbols,m.Dv]
    let B := (phase K).comap (C (σ:=Idx))
    have u (e) : m.forceTerm e i ∈ B := b.term e i
    exact B.neg_mem (B.add_mem (B.add_mem (u .x) (u .y)) (u .z))
  · rw [symbols,m.Dρ];exact radial_mem _ _
  · rw [symbols,m.Dinv]
    exact neg_mem (mul_mem (pow_mem (inverse_mem _ _) _) (radial_mem _ _))

end
end Three.ScaleScalar
