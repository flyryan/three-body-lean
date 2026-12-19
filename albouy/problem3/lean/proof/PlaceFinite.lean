import PlacePredict

/-! A finite list of polynomials in six real direction coordinates suffices. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop}

open MvPolynomial


def orientation (t : Edge) (S : Set Snapshot) : Ideal R where
  carrier := {f | ∀ r∈S, eval (pack (bearing t r.1.pair) (Axial.H t r.1.pair)) f=0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {_ _} i j r k => by rw [map_add,i r k,j r k,zero_add]
  smul_mem' := fun a b i r k => by
    change eval _ (a*b)=0
    rw [map_mul,i r k,mul_zero]

def tests {n : ℕ} (f : Fin n → R) (e z : V ℝ) := ∀ j, eval (pack e z) (f j)=0

theorem finite (t : Edge) (S : Set Snapshot) :
    ∃ (n : ℕ) (f : Fin n → R), admits t S=tests f := by
  obtain ⟨n,f,v⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (orientation t S))
  have e : Ideal.span (Set.range f)=orientation t S := v
  refine ⟨n,f,?_⟩
  funext x y
  apply propext
  change orientation t S≤RingHom.ker (eval (pack x y)) ↔ _
  rw [←e,Ideal.span_le,Set.range_subset_iff]
  exact Iff.rfl

/-- The cone is in the altitude argument only. This is a condition on
the real zero set of the polynomials. -/
def Description (m : Data) (h : ℝ) (S : Set Snapshot) :=
  ∃ t, twin m t=Jacobi.opposite m (Axial.right t) ∧
    ∃ (n : ℕ) (f : Fin n → R), Directions m h t S (tests f)

end
end Three.Place
