module

public import LineBuild.Compare

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]
variable {I : Type} {d : Table I A} {y z : Flight I A} {r w : A} {n : ℕ} {b : Bank A}

def line (n : ℕ) := n+1

def join (s : ℕ→A⟦X⟧) := PowerSeries.mk fun n=>coeff n (s (line n))

def combine (s : ℕ→Triple A⟦X⟧) : Triple A⟦X⟧ :=
  ⟨join fun i=>(s i).x,join fun i=>(s i).y,join fun i=>(s i).z⟩

def diagonal (s : ℕ→Flight I A) : Flight I A :=
  ⟨combine fun i=>(s i).u,combine fun i=>(s i).m,
    combine fun i=>(s i).z,fun j=>join fun i=>(s i).f j⟩

structure Contract (F : Flight I A → Flight I A) : Prop where
  zero (x y : Flight I A) : Same 0 (F x) (F y)
  succ {n : ℕ} {x y : Flight I A} : Same n x y → Same (n+1) (F x) (F y)

variable {F : Flight I A → Flight I A}

lemma Contract.prefix (g : Contract F) (n : ℕ) (x y : Flight I A) :
    Same n (F^[line n] x) (F^[line n] y) := by
  induction n with
  | zero => exact g.zero x y
  | succ n h =>
    simp only [line, Function.iterate_succ_apply'] at h ⊢
    exact g.succ h

lemma Contract.buffer (g : Contract F) (x : Flight I A) (n : ℕ) :
    Same n (diagonal (fun k=>F^[k] x)) (F^[line n] x) := by
  have a (i : ℕ) (b : i≤n) : Same i (F^[line i] x) (F^[line n] x) := by
    have o : line n=line i+(n-i):= by unfold line;omega
    rw [o,Function.iterate_add_apply]
    exact g.prefix i x _
  constructor
  · exact ⟨fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).u.xeq i le_rfl,
           fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).u.yeq i le_rfl,
           fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).u.zeq i le_rfl⟩
  · exact ⟨fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).m.xeq i le_rfl,
           fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).m.yeq i le_rfl,
           fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).m.zeq i le_rfl⟩
  · exact ⟨fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).z.xeq i le_rfl,
           fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).z.yeq i le_rfl,
           fun i h=>by simp only [diagonal,combine,join,coeff_mk];exact (a i h).z.zeq i le_rfl⟩
  · intro j i h
    simp only [diagonal,join,coeff_mk]
    exact (a i h).f j i le_rfl

lemma Same.back {x y z : Flight I A} (h : Same n x z) (g : Same n y z) : Same n x y := by
  have l {u v w : A⟦X⟧} (a : Agree n u w) (b : Agree n v w) : Agree n u v :=
    fun i j=>(a i j).trans (b i j).symm
  have p {u v w : Triple A⟦X⟧} (a : Together n u w) (b : Together n v w) :
      Together n u v:=⟨l a.xeq b.xeq,l a.yeq b.yeq,l a.zeq b.zeq⟩
  exact ⟨p h.u g.u,p h.m g.m,p h.z g.z,fun i=>l (h.f i) (g.f i)⟩

theorem Contract.equilibrium (g : Contract F) (x : Flight I A) :
    F (diagonal fun k=>F^[k] x)=diagonal fun k=>F^[k] x := by
  apply all_same
  intro n
  refine Same.back ?_ (g.buffer x n)
  cases n with
  | zero => exact g.zero _ x
  | succ n =>
    rw [show line (n+1)=line n+1 from rfl,Function.iterate_succ_apply']
    exact g.succ (g.buffer x n)

theorem Contract.only (g : Contract F) (e : F y=y) (l : F z=z) : y=z := by
  apply all_same
  intro n
  induction n with
  | zero => simpa only [e,l] using g.zero y z
  | succ n a => simpa only [e,l] using g.succ a

end

end LineBuild
