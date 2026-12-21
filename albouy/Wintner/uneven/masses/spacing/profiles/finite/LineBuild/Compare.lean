module

public import LineBuild.Step

@[expose] public section
namespace LineBuild
noncomputable section
open LineRadial LineVary PowerSeries Finset
variable {A : Type} [CommRing A]
variable {I : Type} {d : Table I A} {y z : Flight I A} {r w : A} {n : ℕ} {b : Bank A}

structure Together (n : ℕ) (x y : Triple A⟦X⟧) : Prop where
  xeq : Agree n x.x y.x
  yeq : Agree n x.y y.y
  zeq : Agree n x.z y.z

structure Same (n : ℕ) (x y : Flight I A) : Prop where
  u : Together n x.u y.u
  m : Together n x.m y.m
  z : Together n x.z y.z
  f (i : I) : Agree n (x.f i) (y.f i)

lemma Together.lane {x y : Triple A⟦X⟧} (e : Together n x y) (d : Table I A) (i : I) :
    Agree n (LineRadial.lane d x i) (LineRadial.lane d y i) :=
  (e.xeq.add ((Agree.same _).mul e.yeq)).add ((Agree.same _).mul e.zeq)

variable [Fintype I] in
lemma Shared.scan {v f : I→A⟦X⟧} (a : I→A) (p : ∀ i,Agree n (v i) (f i)) :
    Agree n (LineRadial.scan a v) (LineRadial.scan a f) := by
  intro j b
  rw [scanned,scanned]
  exact congrArg (takeWith a) (funext fun i=>p i j b)

lemma Same.load (e : Same n y z) {x t : Triple A⟦X⟧} (a : Together n x t)
    (d : Table I A) (i : I) :
    Agree n (LineRadial.load d y x i) (LineRadial.load d z t i) :=
  (a.lane d i).mul (e.f i)

lemma same_radius (u : Together n y.u z.u) (m : Together n y.m z.m)
    (a : Together n y.z z.z) (d : Table I A) (r w : A) (i : I) :
    Agree n (rad d y r w i) (rad d z r w i) :=
  ((u.lane d i).quad.add ((Agree.same _).mul (m.lane d i).quad)).add
    ((Agree.same _).mul (a.lane d i).quad)

theorem all_same (p : ∀ n,Same n y z) : y=z := by
  have a (u v : Triple A⟦X⟧) (m : ∀ n,Together n u v) : u=v := by
    have x:=PowerSeries.ext fun i=>(m i).xeq i le_rfl
    have y:=PowerSeries.ext fun i=>(m i).yeq i le_rfl
    have z:=PowerSeries.ext fun i=>(m i).zeq i le_rfl
    cases u; cases v; simp_all
  have l:=a y.u z.u (fun i=>(p i).u)
  have t:=a y.m z.m (fun i=>(p i).m)
  have r:=a y.z z.z (fun i=>(p i).z)
  have f : y.f=z.f:=funext fun i=>PowerSeries.ext fun j=>(p j).f i j le_rfl
  cases y;cases z;simp_all

end

end LineBuild
