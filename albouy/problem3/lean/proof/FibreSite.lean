import FibreInverse

/-! The planar system read from the two physical position differences.
This construction uses only positions, real constants and the axes. -/
namespace Three.RealPhase.Fibre.Mix
noncomputable section
open ZPlane
variable {E : Type} [Field E] (g : Mix E) (A : Axes E) (m : Data)
   (h : ℝ) (φ : Phase →+* E)

def site : Body E where
  x := A.plus (g.L (first φ))
  r := A.plus (g.R (first φ) (second φ))
  y := A.minus (g.L (first φ))
  d := A.minus (g.R (first φ) (second φ))
  a := g.dir
  b := g.alt
  ρ i := φ (rootVar (edge i))
  κ i := scalar φ (m.coupling (edge i))
  h := scalar φ h

lemma pos_side :
    φ ∘ edgeP .z=first φ+second φ := by
  rw [←position_edge]
  change φ ∘ ((position ∘ Sum.inl)+(position ∘ Sum.inr))=_
  rw [map_addv];rfl

lemma edge_split (i : Fin 3) : φ ∘ edgeP (edge i)=
    g.dir i • g.L (first φ)+g.alt i • g.R (first φ) (second φ) := by
  fin_cases i
  · change first φ=g.a • g.L (first φ)+(0:E) • _
    rw [g.left,zero_smul,add_zero]
  · exact (g.right _ _).symm
  · change φ ∘ edgeP .z=(g.a+g.c) • g.L (first φ)+g.b • g.R (first φ) (second φ)
    rw [pos_side,add_smul,add_assoc,g.left,g.right]

lemma side_plus (i : Fin 3) :
    (g.site A m h φ).ξ i=A.plus (φ ∘ edgeP (edge i)) := by
  rw [g.edge_split φ i,Axes.plus,A.comp_add,A.comp_scale,A.comp_scale];rfl

lemma side_minus (i : Fin 3) :
    (g.site A m h φ).η i=A.minus (φ ∘ edgeP (edge i)) := by
  rw [g.edge_split φ i,Axes.minus,A.comp_add,A.comp_scale,A.comp_scale];rfl

lemma site_nr (i) : (g.site A m h φ).ρ i≠0 := ((root_unit (edge i)).map φ).ne_zero

variable {g m φ A}

lemma Fits.constants (k : g.Fits m (scalar φ)) :
    (g.site A m h φ).Constants (A.base (scalar φ)).toSubring := by
  let B := A.base (scalar φ)
  have s : ∀ v∈(scalar φ).range, v∈B := by rintro _ ⟨r,rfl⟩;exact A.real r
  have a := s g.a k.ra
  have b := s g.b k.rb
  have c := s g.c k.rc
  refine ⟨field_of _,?_,?_,fun _ => A.real _,A.real _⟩
  · intro i
    fin_cases i
    · exact a
    · exact c
    · exact B.add_mem a c
  · intro i
    fin_cases i
    · exact B.zero_mem
    · exact b
    · exact b

lemma Fits.shape (k : g.Fits m (scalar φ)) (s : Aligned A (first φ) (second φ)) :
    (g.site A m h φ).Shape := by
  refine ⟨rfl,(zero_add g.b).symm,g.det,k.dot,?_,?_⟩
  · intro i
    exact (map_ne_zero_iff (scalar φ) (scalar φ).injective).mpr (m.coupling_pos (edge i)).ne'
  intro i
  have u : A.n ⋆₃ (φ ∘ edgeP (edge i))=0 := by
    have t := g.stays s.nx s.ny
    rw [g.edge_split,dot_add,dot_mul,dot_mul,t.1,t.2,mul_zero,mul_zero,zero_add]
  rw [g.side_plus,g.side_minus,A.square u,←map_dot,←root_square,map_mul];rfl

end
end Three.RealPhase.Fibre.Mix
