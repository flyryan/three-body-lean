import CollinearProjection

/-! Every moving position in the proposed family admits a continuum of velocities at the prescribed energy. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {σ : Edge → ℝ} {J : V ℝ → Prop} {U : V ℝ}


lemma straightRow (y : Along .x (fun _ => U) x) : Row U x := by
  obtain ⟨a,i⟩ := y false
  obtain ⟨b,l⟩ := y true
  refine ⟨⟨a,i⟩,⟨(b-a)/2,?_⟩⟩
  change B .x x+B .y x+B .y x=b • U at l
  change B .x x=a • U at i
  rw [i] at l
  funext j
  have z := congrFun l j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at z ⊢
  linear_combination z/2

lemma Lines.full (d : Lines m h S σ J) (i : r∈S) (n : r.2.pair≠0) :
    Full S r.1 := by
  have f := (d r).mp i
  have k := Place.nonzero (base_ne f.valid .x) (Place.positive f.valid .x).ne'
  apply continuum (t:=.x) (w:=fun _ => bearing .x r.1.pair) f.valid.2.2 n (fun _ => k)
  intro v a x l
  refine (d (r.1,v)).mpr ⟨⟨f.valid.1,f.valid.2.1,a⟩,?_,f.order,f.line,straightRow l⟩
  change m.energy r.1 v=h
  rw [Data.energy,x]
  exact f.energy

lemma Lines.smaller (d : Lines m h S σ J) (i : r∈S) :
    ∃ v : Triple, (Place.half m r.1,v)∈S ∧ v.pair≠0 := by
  have p := (d.project r.1).mp ⟨r.2,i⟩
  obtain ⟨b,l⟩ := Place.reduce p.apart p.center p.energy
  have n : (0:ℝ)<1/2 := by norm_num
  have e (j) : bearing j (Place.half m r.1).pair=bearing j r.1.pair := by
    rw [Place.half,body_pair]
    exact sameBearing (t:=j) (Axial.scale _ j false _) n
  have y : Position m h σ J (Place.half m r.1) := by
    refine ⟨(Triple.admissible _).mp (by rw [Place.half,body_pair];exact b),
      m.body_centered _,l.le,?_,?_⟩
    · intro j
      rw [e,e,p.order j]
    rw [e]
    exact p.line
  obtain ⟨v,j⟩ := (d.project _).mpr y
  have f := (d _).mp j
  exact ⟨v,j,nonrest f.valid f.energy l⟩

end
end Three.Collinear
