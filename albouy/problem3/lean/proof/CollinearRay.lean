import CollinearOrder

/-! A real unit direction satisfying all the direction equations admits a specialization. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {σ : Edge → ℝ} {k : Link (φ.comp sc) (RingHom.id ℝ)} {J : V ℝ → Prop}


open MvPolynomial

/-- Polynomials in a direction vector. The last three slots are set to zero. -/
def ideal (S : Set Snapshot) : Ideal R where
  carrier := {f | ∀ r∈S, eval (pack (bearing .x r.1.pair) 0) f=0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {_ _} i j r l => by rw [map_add,i r l,j r l,zero_add]
  smul_mem' := fun a b i r l => by
    change eval _ (a*b)=0
    rw [map_mul,i r l,mul_zero]

def ray (S : Set Snapshot) (u : V ℝ) := ideal S ≤ RingHom.ker (eval (pack u 0))

lemma realRay (i : r∈S) : ray S (bearing .x r.1.pair) := fun _ p => p r i

lemma polynomial (S : Set Snapshot) :
    ∃ (n : ℕ) (f : Fin n → R), ray S=fun u => Place.tests f u 0 := by
  obtain ⟨n,f,v⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (ideal S))
  have e : Ideal.span (Set.range f)=ideal S := v
  refine ⟨n,f,?_⟩
  funext u
  apply propext
  rw [ray,←e,Ideal.span_le,Set.range_subset_iff]
  exact Iff.rfl

lemma fromRay {u : V ℝ} (w : Ruler.At m h ℓ S φ) (i : ray S u) :
    ∃ L : Link (φ.comp sc) (RingHom.id ℝ), L.vec (Place.unit φ .x) u := by
  have z {A : Type} [Field A] (f : Phase →+* A) :
      f ∘ Place.frame .x 0=pack (Place.unit f .x) 0 := by
    rw [readFrame,show f ∘ (0 : V Phase)=0 from funext fun _ => map_zero _]
  have p (f : R) (b : eval₂ (φ.comp sc) (pack (Place.unit φ .x) 0) f=0) :
      eval (pack u 0) f=0 := by
    rw [←z] at b
    apply i
    intro r l
    rw [←shot (w.valid r l),←z]
    exact (Place.phase w (Place.frame .x 0) f).mp b r l
  obtain ⟨L,k⟩ := baseLink p
  exact ⟨L,fun j => k (.inl j)⟩

end
end Three.Collinear
