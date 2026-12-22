import RulerProportion

/-! Relative accelerations on a line as scalar functions of the directed ratio. No permutation or preferred order of the bodies is assumed. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : ℝ}


def unitForce (t : ℝ) := t/|t|^3
def leftForce (m : Data) (t : ℝ) :=
  m.m₃*unitForce t-m.m₁-m.m₂-m.m₃*unitForce (1+t)
def rightForce (m : Data) (t : ℝ) :=
  m.m₁-m.m₁*unitForce (1+t)-(m.m₂+m.m₃)*unitForce t
def factor (m : Data) (u : V ℝ) := m.G/(len u)^3

lemma one_force : unitForce 1=1 := by simp [unitForce]
lemma stretch (u : V ℝ) (t : ℝ) : len (t • u)=|t| *len u := by
  rw [len,mul_dot,dot_mul,←mul_assoc,Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self_eq_abs];rfl

lemma pull (m : Data) (s : ℝ) (u : V ℝ) (t) :
    m.pull s (t • u)=(factor m u*s*unitForce t) • u := by
  rw [Data.pull,stretch,smul_smul,factor,unitForce,mul_pow]
  congr 1
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma other {q : Triple} (p : y q.pair=t • x q.pair) :
    q.c-q.a=(1+t) • (q.b-q.a) := by
  change q.c-q.b=t • (q.b-q.a) at p
  rw [add_smul,one_smul,←p]
  abel

lemma nonzero (p : y r.1.pair=t • x r.1.pair) (v : m.Valid r) :
    t≠0 ∧ 1+t≠0 := by
  have z := other p
  change r.1.c-r.1.b=t • (r.1.b-r.1.a) at p
  constructor
  · intro a
    rw [a,zero_smul,sub_eq_zero] at p
    exact v.1.2.1 p.symm
  intro b
  rw [b,zero_smul,sub_eq_zero] at z
  exact v.1.2.2 z.symm

lemma positive_factor (v : m.Valid r) : 0<factor m (x r.1.pair) :=
  div_pos m.hG (pow_pos (Real.sqrt_pos.mpr (norm_positive (x_ne v))) _)

lemma direct (m : Data) {q : Triple} (p : y q.pair=t • x q.pair) :
    x (m.acceleration q).pair=(factor m (x q.pair)*leftForce m t) • x q.pair ∧
    y (m.acceleration q).pair=(factor m (x q.pair)*rightForce m t) • x q.pair := by
  have v := other p
  have x₁ (s) : m.pull s (q.b-q.a)=(factor m (q.b-q.a)*s) • (q.b-q.a) := by
    simpa only [one_smul,one_force,mul_one] using pull m s (q.b-q.a) 1
  change q.c-q.b=t • (q.b-q.a) at p
  rw [show x q.pair=q.b-q.a from rfl]
  constructor <;> funext i <;>
    simp only [x,y,Triple.pair,pack,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,
      Data.acceleration,p,v,x₁,pull,leftForce,rightForce,Pi.add_apply,Pi.sub_apply,
      Pi.neg_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end
end Three.Ruler
