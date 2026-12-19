import PlaceHalf

/-! Nonempty families satisfying the direction test always contain moving states. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop}


def half (m : Data) (q : Triple) := m.body (((1:ℝ)/2) • q.pair)

lemma nonrest (i : m.Valid r) (e : m.energy r.1 r.2=h) (k : 0<h+m.potential r.1) :
    r.2.pair≠0 := by
  rw [←e,Data.energy,sub_add_cancel] at k
  intro l
  have b := ordinary m i.2.2
  rw [l,Oval.weight,show B .x (0:Point)=0 from zero_axis .x false,
    show B .y (0:Point)=0 from zero_axis .y false,
    show B .z (0:Point)=0 from zero_axis .z false,zero_dot,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at b
  exact (mul_pos (mul_pos two_pos m.mass_pos) k).ne b

lemma Directions.smaller (d : Directions m h t S J) (i : r∈S) :
    ∃ v : Triple, (half m r.1,v)∈S ∧ v.pair≠0 := by
  have p := (d.project r.1).mp ⟨r.2,i⟩
  obtain ⟨b,l⟩ := reduce p.apart p.center p.energy
  have n : (0:ℝ)<1/2 := by norm_num
  have y : Position m h t J (half m r.1) := by
    refine ⟨(Triple.admissible _).mp (by rw [half,body_pair];exact b),
      m.body_centered _,l.le,?_,?_⟩
    · rw [half,body_pair,shrink _ _ n,shrink _ _ n,p.arms]
    rw [half,body_pair,sameBearing (Axial.scale _ _ false _) n]
    change J _ (Axial.axis t true _)
    rw [Axial.scale]
    exact d.cone _ _ p.altitude _
  obtain ⟨v,i⟩ := (d.project _).mpr y
  have f := (d.test _).mp i
  exact ⟨v,i,nonrest f.valid f.energy l⟩

end
end Three.Place
