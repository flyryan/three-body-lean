import CollinearTriple

/-! A proposed state is tested by its directed axis, its order and motion parallel to the axis. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {σ : Edge → ℝ} {k : Link (φ.comp sc) (RingHom.id ℝ)} {J : V ℝ → Prop}


structure Test (m : Data) (h : ℝ) (σ : Edge → ℝ) (J : V ℝ → Prop) (r : Snapshot) : Prop where
  valid : m.Valid r
  energy : m.energy r.1 r.2=h
  order : Order σ r.1.pair
  line : J (bearing .x r.1.pair)
  rate : Row (bearing .x r.1.pair) r.2.pair

def Lines (m : Data) (h : ℝ) (S : Set Snapshot) (σ : Edge → ℝ) (J : V ℝ → Prop) :=
  ∀ r : Snapshot, r∈S ↔ Test m h σ J r

lemma parallel {T : V ℝ} (v : m.Valid r) :
    B .x r.1.pair ×₃ T=0 ↔ ∃ a : ℝ, T=a • bearing .x r.1.pair := by
  constructor
  · intro b
    obtain ⟨x,i⟩ := tilt_real (base_ne v .x) b
    exact ⟨x*dist r.1.pair .x,by rw [bearing,mul_smul,unnorm _ (Place.positive v .x).ne',i]⟩
  rintro ⟨a,rfl⟩
  rw [bearing,normed,cross_scaled,cross_scaled,cross_self,smul_zero,smul_zero]

lemma Order.row (o : Order σ r.1.pair) (v : m.Valid r) :
    Row (bearing .x r.1.pair) r.1.pair := by
  refine ⟨⟨_,(unnorm _ (Place.positive v .x).ne').symm⟩,?_⟩
  have e : dist r.1.pair .y • bearing .y r.1.pair=B .y r.1.pair := unnorm _ (Place.positive v .y).ne'
  rw [o,smul_smul] at e
  exact ⟨_,e.symm⟩

lemma Lines.fixed (l : Lines m h S σ J) : Ruler.Fixed S := by
  intro r i
  have f := (l r).mp i
  exact ⟨(f.order.row f.valid).area,(parallel f.valid).mpr f.rate.1,(parallel f.valid).mpr f.rate.2⟩

lemma member (s : S ⊆ m.shell h 0) (f : Ruler.Fixed S)
    (w : Ruler.At m h 0 S φ) (d : Same φ σ) (i : r∈S) : Test m h σ (ray S) r :=
  ⟨(s i).1,(s i).2.1,see w d i,realRay i,
    (parallel (s i).1).mp (f _ i).2.1,(parallel (s i).1).mp (f _ i).2.2⟩

end
end Three.Collinear
