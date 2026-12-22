import LineCompleteFinal

/- Removing algebraicity from the necessity part of LineComplete.classify
   fails on a single radial Euler solution with positive Kepler energy. -/
namespace Three.IndependentOutward
noncomputable section
open Set RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace
open Ruler Axial LineShape LineOrbit LineLaunch LineKepler

def grav : Data := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def ray (s : ℝ) : V ℝ := ![s,0,0]
def row (s : ℝ) : Triple := ⟨ray (-s),ray 0,ray s⟩
def start (s:ℝ) : Snapshot := (row 1,row s)
def rise (b:Snapshot) := x b.1.pair ⋆₃ x b.2.pair
def outgoing : Set Snapshot := {b | b∈hull grav (start 2) ∧ 0<rise b}

lemma state_valid (s:ℝ) : grav.Valid (start s) := by
  constructor
  · refine ⟨?_,?_,?_⟩ <;> intro q <;> have a := congrFun q 0 <;> norm_num [start,row,ray] at a
  constructor <;> unfold Centered <;> funext i <;> fin_cases i <;> norm_num [grav,start,row,ray]

lemma central_one : central grav 1 := by
  norm_num [central,leftForce,rightForce,unitForce,grav]

lemma shape (s:ℝ) : Alike grav (start s) 1 := by
  have e (t:ℝ) : Ruler.y (row t).pair= (1:ℝ) • Ruler.x (row t).pair := by
    funext i
    fin_cases i <;> norm_num [row,ray,Ruler.x,Ruler.y,Triple.pair,pack]
  exact ⟨e _,e _,same_force central_one (e _)⟩

lemma change : start (-2) ∈ hull grav (start 2) := by
  rw [LineFiber.full (state_valid 2) (shape 2)]
  refine ⟨state_valid _,shape _,?_,?_,?_⟩
  · funext i
    fin_cases i <;> norm_num [LineKepler.moment,start,row,ray,Ruler.x,Triple.pair,pack,cross]
  · funext i
    fin_cases i <;> norm_num [eccentric,Hodograph.eccentric,bearing,radius,LineKepler.moment,start,row,ray,
      Ruler.x,Triple.pair,pack,cross]
  · norm_num [LineKepler.energy,Hodograph.energy,radius,start,row,ray,Ruler.x,Triple.pair,pack,dot3]

lemma speed : LineKepler.energy (Ruler.μ grav 1) (start 2)=3/2 := by
  norm_num [LineKepler.energy,Hodograph.energy,radius,start,row,ray,Ruler.x,
    Triple.pair,pack,dot3,len,Ruler.μ,grav,leftForce,unitForce]

lemma current (s:ℝ) : rise (start s)=s := by
  norm_num [rise,start,row,ray,Ruler.x,Triple.pair,pack,dot3]


lemma no_stop {b:Snapshot} (i:b∈hull grav (start 2)) : rise b≠0 := by
  have s:Same grav 1 (start 2) b := (LineFiber.full (state_valid 2) (shape 2)).mp i
  have z:LineKepler.moment (start 2)=0 := by
    funext j
    fin_cases j <;> norm_num [LineKepler.moment,start,row,ray,Ruler.x,Triple.pair,pack,cross]
  have k:LineKepler.energy (Ruler.μ grav 1) b=3/2 := s.speed.trans speed
  have u:=norm_positive (x_ne s.valid)
  have r:0<radius b:=Real.sqrt_pos.mpr u
  have f:=central_one.attractive
  unfold LineKepler.energy Hodograph.energy at k
  have w:0<x b.2.pair ⋆₃ x b.2.pair:=by
    linarith only [k,div_pos (mul_pos (by norm_num : (0:ℝ)<2) f) r]
  have j:=cross_sq (x b.1.pair) (x b.2.pair)
  intro m
  change x b.1.pair ⋆₃ x b.2.pair=0 at m
  change LineKepler.moment b ⋆₃ LineKepler.moment b=_ at j
  rw [s.spin,z,zero_dot,m,zero_pow (by decide: (2:ℕ)≠0),sub_zero] at j
  exact (mul_pos u w).ne j

theorem persists : grav.Persists outgoing := by
  intro I p v A s t u w i
  have j: ∀ r∈I, (p r,v r) ∈ hull grav (start 2) :=
    fun _ a=>persistent _ _ A u a i.1
  refine ⟨j t w,?_⟩
  by_contra! k
  have b : ContinuousOn (fun r=>rise (p r,v r)) I := by
    intro r e
    have a (i:Fin 3) : ContinuousAt (fun t=>x (p t).pair i) r :=
      ((A.first r e).b i).continuousAt.sub ((A.first r e).a i).continuousAt
    have c (i:Fin 3) : ContinuousAt (fun t=>x (v t).pair i) r :=
      ((A.second r e).b i).continuousAt.sub ((A.second r e).a i).continuousAt
    exact ((((a 0).mul (c 0)).add ((a 1).mul (c 1))).add ((a 2).mul (c 2))).continuousWithinAt
  obtain ⟨r,l,g⟩:=A.interval.intermediate_value w u b (show (0:ℝ)∈Icc (rise (p t,v t)) (rise (p s,v s)) from ⟨k,i.2.le⟩)
  exact no_stop (j r l) g

theorem failure :
    (∀ r∈outgoing,grav.Valid r) ∧ Straight outgoing ∧ grav.Persists outgoing ∧
    start 2∈outgoing ∧ start (-2)∈hull grav (start 2) ∧ start (-2)∉outgoing ∧
    ¬LineComplete.covered grav outgoing ∧ ¬LineComplete.sliced grav outgoing := by
  have v:∀ r∈outgoing,grav.Valid r:=fun _ i=>i.1.1
  have t:AlongLine (start 2) := by
    refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
      norm_num [area,Ruler.x,Ruler.y,Triple.pair,pack,start,row,ray,cross]
  have s:Straight outgoing:=fun _ i=>LineLaunch.straight (state_valid 2) t _ i.1
  have h:start 2∈outgoing:=⟨seed (state_valid 2),by rw [current];norm_num⟩
  have y:start (-2)∉outgoing :=fun i=>
    (show ¬ 0<rise (start (-2)) by rw [current];norm_num) i.2
  have l:¬LineComplete.covered grav outgoing:=by
    intro c
    obtain ⟨g,b⟩:=c _ h
    rw [←LineComplete.identified (state_valid 2) g] at b
    exact y (b change)
  exact ⟨v,s,persists,h,change,y,l,fun a=>l ((LineComplete.classify v a).mp ⟨s,persists⟩)⟩

#print axioms failure
end
end Three.IndependentOutward
