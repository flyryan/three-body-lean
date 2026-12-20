module

public import LineTest.Reduce
public import LineTest.Gaps

@[expose] public section
namespace LineTest
open Set Filter Topology Horizon Tilt Four Compass Survey LineGuard
open scoped Matrix
variable {x : Input} {f : Label→Label} {u : Row Label ℝ} {G l : ℝ}
  {a b c d : ℚ} {I : Set ℝ} {q v : ℝ→Row Label ℝ}

open Verdict

def branch (x : Input) (f : Label→Label) : Bool :=
  let a:=coordinate x f 2
  let b:=coordinate x f 3
  decide (∀ i j, f i=f j → i=j) && decide (2<a ∧ a<b) && lengths x f a b &&
    near a 3 && near b 6 && near (multiplier (x.mass ∘ f) a b) 8

def hit (x : Input) : Bool :=
  decide (∀ i j, x.mass i=x.mass j → i=j) &&
    decide (∃ i j k l : Label,branch x ![i,j,k,l] = true)

lemma ordered (g : 0<G) (w : edge u=x.squares) (e : Apart u)
    (m : Function.Injective x.mass) (j : branch x f=true) :
    ¬Realizable G x.masses u := by
  simp only [branch,Bool.and_eq_true,decide_eq_true_eq] at j
  obtain ⟨⟨⟨⟨⟨hf,h,k⟩,ha⟩,r⟩,s⟩,t⟩:=j
  let σ : Equiv.Perm Label := Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp (fun {i j}=>hf i j))
  rintro ⟨T,q,v,p⟩
  have l : Separate (fun i=>G*x.masses i) (Ioi T) q v u :=
    ⟨p.physical,eventually_gt_atTop _,e,p.linear⟩
  have y : ∀ᶠ z in atTop,Beam.leanOn (q z ∘ σ) := by
    filter_upwards [eventually_gt_atTop T] with z hz
    obtain ⟨n,b,a⟩:=p.planar z hz
    exact ⟨n,b,fun i j=>a (σ i) (σ j)⟩
  have b : Function.Injective (fun i=>G*x.masses i) := by
    intro i j eq
    apply m
    have d:=mul_left_cancel₀ g.ne' eq
    exact_mod_cast (show (x.mass i:ℝ)=x.mass j from d)
  have n : (x.mass ∘ f) 0≠0 := by
    have d:=p.physical.mass (f 0)
    change 0<G*(x.mass (f 0):ℝ) at d
    intro hw
    simp [Function.comp_apply] at hw
    simp [hw] at d
  have z:=LinePack.fixed_of_chart (StepTest.reordered l σ) (aligned w ha)
    (by exact_mod_cast h) (by exact_mod_cast k) y (b.comp σ.injective)
    (fun _=>chart g.ne' (x.mass ∘ f) n h k r s t)
  obtain ⟨v,c,a⟩:=z
  apply p.changes
  refine ⟨v,c,?_⟩
  intro z hz i j
  simpa using a z hz (σ.symm i) (σ.symm j)

def answer (x : Input) : Verdict :=
  if StepTest.answer x=centralGap ∧ hit x=true then no else StepTest.answer x

theorem answer_ok (g : 0<G) (x : Input) :
    Specification G x (answer x) ∧
      (answer x=centralGap → hit x=false ∧ ∀ u,edge u=x.squares → ∀ σ : Equiv.Perm Label,
        ¬EqualStep.Spaced (u ∘ σ)) := by
  obtain ⟨k,j⟩:=StepTest.answer_ok g x
  rw [answer]
  split
  · rename_i h
    obtain ⟨l,f⟩:=h
    rw [l] at k
    refine ⟨⟨k.1,?_⟩,by simp⟩
    rintro ⟨u,w,d⟩
    simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨m,i,j,k',l',a⟩:=f
    exact ordered g w (k.2 u w).2.1 (fun {r s}=>m r s) a d
  · rename_i h
    exact ⟨k,fun s=>⟨Bool.eq_false_iff.mpr (fun a=>h ⟨s,a⟩),j s⟩⟩

end LineTest
