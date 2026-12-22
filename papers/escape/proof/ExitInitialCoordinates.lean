import ExitShiftFinal

/-! Clear the inverse square at the level of one coordinate. -/
namespace Three.ExitInitial
noncomputable section
open Polynomial ExitPartial ExitRank Filter Topology 
variable {a b c L Y : Edge → ℝ} {s e t r x : ℝ} {f : MvPolynomial Edge ℝ} {F B : Polynomial Form} {d n : ℕ}


def orbit (a b c : Edge→ℝ) (s : ℝ) := curve (RingHom.id ℝ) s a b c
def velocity (a b : Edge→ℝ) (s : ℝ) := tangent (RingHom.id ℝ) s a b
def query (a b c : Edge→ℝ) (s : ℝ) (L : Edge→ℝ) (t : ℝ) (j : Edge) :=
  (orbit a b c s j+t*L j)/t^2

def test (s : ℝ) (L : Edge→ℝ) (t : ℝ) : Polynomial Form →+* ℝ :=
  eval₂RingHom (value (RingHom.id ℝ) s L) t

lemma scalar (s : ℝ) (L : Edge→ℝ) (t : ℝ) (F : Form) :
    test s L t (C F)=value (RingHom.id ℝ) s L F :=
  eval₂_C _ _

lemma var (s : ℝ) (L : Edge→ℝ) (t : ℝ) : test s L t X=t :=
  eval₂_X _ _

def position (a b c : Edge→ℝ) (i : Edge) : Form :=
  MvPolynomial.X none ^ 2*MvPolynomial.C (a i) +
    MvPolynomial.X none * MvPolynomial.C (b i) + MvPolynomial.C (c i)

lemma at_q (a b c : Edge→ℝ) (s : ℝ) (L : Edge→ℝ) (i : Edge) :
    value (RingHom.id ℝ) s L (position a b c i) = orbit a b c s i := by
  simp only [position,orbit,curve,map_add,map_mul,map_pow,at_time,ExitPartial.const]

def atom (a b c : Edge→ℝ) (i : Edge) : Polynomial Form :=
  C (position a b c i) + X*C (MvPolynomial.X (some i))

lemma at_atom (a b c : Edge→ℝ) (s : ℝ) (L : Edge→ℝ) (u : t≠0) (i : Edge) :
    test s L t (atom a b c i) = t^2*query a b c s L t i := by
  rw [atom,map_add,map_mul,scalar,scalar,var,at_q,coord,query,
    mul_div_cancel₀ _ (pow_ne_zero _ u)]

end
end Three.ExitInitial
