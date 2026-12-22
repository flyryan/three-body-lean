import TiltAngle

/-! At arbitrary height, compare two independent vertical drops
with the number of equations on the projected positions. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open Restriction Symmetry MvPolynomial

variable {P : Ideal Phase} {m : Data} {h : ℝ} {ℓ : V ℝ}

structure Full (m : Data) (h : ℝ) (ℓ : V ℝ) (P : Ideal Phase) : Prop where
  prime : P.IsPrime
  tight : ∃ e : ℕ∞, e≠⊤ ∧ e+1≤(projection P).height ∧ P.height≤e+1+1+1+1+1
  joint : m.joint h ℓ≤P
  tri : ∃ i, normalXY i∉P

lemma barrier (k : Full m h ℓ P) {B} (b : B∈P) {D Z : Phase → Phase}
    (d : Law D) (z : Law Z) (df : ∀ c : domain, D (C c)=0)
    (zf : ∀ c : domain, Z (C c)=0)
    (db : D B∉P) (zb : Z B=0)
    (dl : ∀ i, D (m.errL ℓ i)∈P)
    (zl : ∀ i, Z (m.errL ℓ i)∈P)
    (dd : ∀ i, D (D (m.errL ℓ i))=0)
    (zd : ∀ i, Z (D (m.errL ℓ i))=0)
    (zz : ∀ i, Z (Z (m.errL ℓ i))=0) :
    Z (Z (m.H-sc h))∈P := by
  by_contra t
  obtain ⟨a,l⟩ := joint_le.mp k.joint
  have r : core z P<P := by
    by_cases u : Z (m.H-sc h)∈P
    · exact proper_core z u t
    exact proper_core z a u
  have u := core_prime sc z k.prime
  have w : core d (core z P)<core z P :=
    proper_core d (core_fixed z zb b) (fun g => db (r.le g))
  have v := core_prime sc d u
  obtain ⟨j,fin,g,h₀⟩ := k.tight
  have t₁ := rank_step k.prime u r h₀
  have t₂ := rank_step u v w t₁
  have e : ∀ i, m.errL ℓ i∈core d (core z P) := fun i =>
    core_once d (core_once z (l i) (zl i) (zz i)) (core_fixed z (zd i) (dl i)) (dd i)
  obtain ⟨i,n⟩ := k.tri
  have f : projection P ≤ projection (core d (core z P)) :=
    fun F g => core_fixed d (df (pos F)) (core_fixed z (zf (pos F)) g)
  have y := Tilt.angular (len:=j) v t₂ e
    ⟨i,fun t => n (r.le (w.le t))⟩
  have bounds := g.trans ((Ideal.height_mono f).trans y)
  exact (lt_irrefl j) ((ENat.add_one_le_iff fin).mp bounds)

end
end Three.RealPhase.Data.Freedom
