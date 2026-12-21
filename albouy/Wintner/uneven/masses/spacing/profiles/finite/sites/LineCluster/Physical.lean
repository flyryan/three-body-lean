module

public import LineCluster.Sharp

@[expose] public section
namespace LineCluster
noncomputable section
open scoped Matrix Classical
open Four LineCensus LineBalance Set Filter Topology
variable {m : Label→ℝ} {a b c d : ℝ}


open Tilt Beam
variable {r G : ℝ} {I : Set ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {x : V ℝ}

def Reversed (m : Label→ℝ) (I : Set ℝ) (q v : ℝ→Row Label ℝ) :=
  ((∀ t∈I,Chords.Central EqualStep.flip m (q t) ∧
     Chords.Central EqualStep.flip m (v t)) ∨
    ∃ (e : V ℝ) (s : Bool),e ⬝ᵥ e=1 ∧ ∀ t∈I,
      Linked EqualStep.flip e s (q t) ∧ Linked EqualStep.flip e s (v t)) ∧
  ∀ t∈I,∀ i j,
    len (q t (EqualStep.flip i)-q t (EqualStep.flip j))=len (q t i-q t j) ∧
    len (v t (EqualStep.flip i)-v t (EqualStep.flip j))=len (v t i-v t j)

/-- In the excluded central range, one prescribed permutation is a
symmetry of both positions and velocities throughout the interval. -/
theorem physical (e : Cut r) (g : 0<G) (p : ∀ i,0<m i)
    (s : Horizon.Separate (fun i=>G*m i) I q v u) (f : ∀ᶠ t in atTop, Horizon.Flat (q t))
    (z : ¬Plane I q) (l : Line x u) (d : x ⬝ᵥ x=1)
    (k : StrictMono (Beam.angle u x))
    (h : Beam.angle u x 1-Beam.angle u x 0=a)
    (j : Beam.angle u x 2-Beam.angle u x 1=b)
    (t : Beam.angle u x 3-Beam.angle u x 2=c)
    (w : r*max a c≤b) :
    a=c ∧ PairedOrder m ∧ Reversed m I q v := by
  have o : OptionAt m a b c:=⟨G,g,I,q,v,u,x,s,f,z,l,d,k,h,j,t⟩
  obtain ⟨ha,hb,hc⟩:=o.positive
  obtain ⟨pm,vw⟩:=(criterion e p ha hb hc w).mp o
  have n : Independent (fun i=>G*m i) u := by
    by_contra hn
    obtain ⟨κ,H⟩:=(steady_iff l d _).mpr hn
    exact w.not_gt (strict e (fun i=>mul_pos g (p i)) ha hb hc ⟨κ,normalize H h j t⟩)
  obtain ⟨_,σ,A,_,_,Y,R⟩:=Keel.moving_plane g p s.run.open_time s.run.interval
    s.run.apart s.run.first (fun t ht i=>by
      rw [←Four.acceleration_formula]
      exact hasDerivAt_pi.mp (s.run.second t ht) i) s.late s.away s.limit f z n
  have D:=Compass.speeds (σ:=σ) s.speeds
    (s.late.mono (fun t ht i j=>(R t ht i j).2)).frequently
  have E : σ=EqualStep.flip:=(identify k A (fun i j=>by
    rw [←LineCensus.span l d,←LineCensus.span l d]
    exact congrArg (fun v : ℝ=>Tilt.root v) (D i j))).1
  subst σ
  exact ⟨vw,pm,Y,R⟩

theorem fixed_gravity (e : Cut r) (g : 0<G) (p : ∀ i,0<m i)
    (x : 0<a) (y : 0<b) (z : 0<c) (w : r*max a c≤b) :
    Allows G m a b c ↔ PairedOrder m ∧ a=c := by
  constructor
  · exact fun s=>(criterion e p x y z w).mp ⟨G,g,s⟩
  rintro ⟨f,rfl⟩
  exact allows g p f x y

#print axioms physical
#print axioms fixed_gravity

end

end LineCluster
