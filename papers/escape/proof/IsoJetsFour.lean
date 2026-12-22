import IsoJetsAltitude

/-! Four vanishing products persist to the next derivative. -/
namespace Three.IsoJets
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Symmetry
variable {A : Type} [CommRing A] {D : A → A} {P : Ideal A} {n : ℕ} {x y : A}


variable {m : Data} {t : Edge} {r : Snapshot} {R : Type} [CommRing R] {φ : Phase →+* R}

def orthogonal (t : Edge) (r : Snapshot) :=
  B t r.1.pair ⋆₃ Axial.H t r.1.pair=0 ∧ B t r.2.pair ⋆₃ Axial.H t r.1.pair=0 ∧
  B t r.1.pair ⋆₃ Axial.H t r.2.pair=0 ∧ B t r.2.pair ⋆₃ Axial.H t r.2.pair=0

structure Four (t : Edge) (φ : Phase →+* R) : Prop where
  xy : φ (B t position ⋆₃ Axial.H t position)=0
  uy : φ (B t velocity ⋆₃ Axial.H t position)=0
  xv : φ (B t position ⋆₃ Axial.H t velocity)=0
  uv : φ (B t velocity ⋆₃ Axial.H t velocity)=0

lemma reading (v : m.Valid r) (t : Edge) :
    Four t (observe (relative r)) ↔ orthogonal t r := by
  have b (q) : observe (relative r) ∘ B t q=B t (observe (relative r) ∘ q) :=
    Axial.hom _ t false _
  have h (q) : observe (relative r) ∘ Axial.H t q=Axial.H t (observe (relative r) ∘ q) :=
    Axial.hom _ t true _
  constructor
  · rintro ⟨a,c,d,e⟩
    simp only [map_dot,b,h,read_q v,read_v v] at a c d e
    exact ⟨a,c,d,e⟩
  rintro ⟨a,c,d,e⟩
  constructor <;> rw [map_dot,b,h] <;> simp only [read_q v,read_v v,a,c,d,e]

lemma raise {x : Phase} (o : observe (relative r) x=0) (d : evaluate m r n (m.derivative x)=0) :
    evaluate m r (n+1) x=0 :=
  read_zero.mpr (increment.mpr ⟨o,read_zero.mp d⟩)

lemma initial {x : Phase} (o : observe (relative r) x=0) : evaluate m r 0 x=0 := by
  apply read_zero.mpr
  intro j i
  rw [Nat.eq_zero_of_le_zero i]
  exact o

lemma stepB (m : Data) (t) (q : Idx → Phase) : m.derivative ∘ B t q=B t (m.derivative ∘ q) :=
  Axial.diff m.law t false q

lemma stepH (m : Data) (t) (q : Idx → Phase) :
    m.derivative ∘ Axial.H t q=Axial.H t (m.derivative ∘ q) :=
  Axial.diff m.law t true q

theorem advance (v : m.Valid r) (a : twin m t=Jacobi.opposite m (Axial.right t))
    (o : Four t (observe (relative r))) (e : Four t (evaluate m r n)) :
    Four t (evaluate m r (n+1)) := by
  let φ:=evaluate m r n
  have inv:=reciprocal φ (same v e.xy)
  have x : m.derivative ∘ B t position=B t velocity := by
    rw [stepB m,show m.derivative ∘ position=velocity from funext m.Dq]
  have y : m.derivative ∘ Axial.H t position=Axial.H t velocity := by
    rw [stepH m,show m.derivative ∘ position=velocity from funext m.Dq]
  obtain ⟨l,k,d,f⟩:=e
  rw [map_dot] at l k d f
  constructor
  · apply raise o.xy
    rw [dif_dot m.law,x,y,map_add,map_dot,map_dot,k,d,add_zero]
  · apply raise o.uy
    rw [dif_dot m.law,stepB m,y,map_add,map_dot,map_dot,base m inv,
      mul_dot,l,f,mul_zero,add_zero]
  · apply raise o.xv
    rw [dif_dot m.law,x,stepH m,map_add,map_dot,map_dot,unmixed a inv,
      dot_mul,l,f,mul_zero,add_zero]
  apply raise o.uv
  rw [dif_dot m.law,stepB m,stepH m,map_add,map_dot,map_dot,
    base m inv,unmixed a inv,dot_mul,mul_dot,k,d,mul_zero,mul_zero,add_zero]

end
end Three.IsoJets
