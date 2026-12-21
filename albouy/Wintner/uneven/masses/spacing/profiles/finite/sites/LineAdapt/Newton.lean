module

public import LineAdapt.Affine

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


open Finset

namespace Switch
variable (b : Switch) {s : Data} {x : Positions}

lemma norm (s : Data) (x : Positions) (r t : ℝ) (n : ℕ) :
    normSq (b.onData s) (b.act x) (b.first r) (b.second r t) n =
    normSq s x r t n := by
  simp only [normSq,normTerm,act,value]
  rfl

lemma factor (s : Data) (x : Positions) (r t : ℝ) (n : ℕ) :
    factorAt (b.onData s) (b.act x) n (b.first r) (b.second r t)=factorAt s x n r t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>rw [factorAt,factorAt]
    | succ n =>
      rw [factorAt,factorAt]
      refine sum_congr rfl fun i _=>?_
      rw [b.norm,ih (n-i) (by omega)]

lemma load (s : Data) (x : Positions) (n : ℕ) (c : Slot) :
    b.pull (loadTerm (b.onData s) (b.act x) n c)=loadTerm s x n c := by
  funext r t
  change loadTerm (b.onData s) (b.act x) n c (b.first r) (b.second r t)=_
  simp only [loadTerm,b.factor,act,value]

lemma step (w : Law s x) (c i : Slot) (n : ℕ) (h : 0<n) :
    b.act x c (n+1) i =
    ((n:ℝ)*((n:ℝ)+1))⁻¹ * s.a *
    ((b.onData s).obs i (loadTerm (b.onData s) (b.act x) n c) +
     shift n*s.rate*b.act x c n i) := by
  let v:Row ℝ :=fun j=>s.obs j (loadTerm s x n c)
  have e : x c (n+1) =
      (((n:ℝ)*((n:ℝ)+1))⁻¹ * s.a) • (v+(shift n*s.rate) • x c n) :=
    funext fun j=>w.step c j n h
  have a : (b.onData s).obs i (loadTerm (b.onData s) (b.act x) n c)=b.matrix v i := by
    change b.matrix (fun j=>s.obs j (b.pull _)) i=_
    rw [b.load]
  rw [a,act,e,map_smul,map_add,map_smul]
  rfl

lemma keep (w : Law s x) (p : s.pitch=b.p) (q : s.slope=0) :
    Law (b.onData s) (b.act x) where
  start i := by
    rw [act,w.start]
    change b.action (basis i)=_
    funext j
    cases i <;> cases j <;> simp [action,basis,triple]
  speed i := by
    rw [act,w.speed]
    change b.action (LineJet.next s i)=_
    funext j
    cases i <;> cases j <;> simp [action,onData,LineJet.next,triple,p,q]
  step := b.step w
  planar n := by
    simp only [count,act,det]
    exact w.planar n
end Switch

end

end LineAdapt
