module

public import LineGrain.Growth

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

variable {k : ℤ} {x f c : PS K}

lemma saved (e : Budget k x) (l : Budget k f) (a : Advance x f)
    (seed : Seed x (coeff 0 c) (coeff 1 c)) (d : ∀ n : ℕ, coeff (n+2) c=0) :
    Budget (k+1) (x-c) := by
  have g:= (step_iff (liftBank K)).mpr ⟨seed,a⟩
  intro i
  rw [map_sub]
  match i with
  | 0 => rw [seed.1,sub_self];exact Cap.zero _
  | 1 => rw [seed.2,sub_self];exact Cap.zero _
  | n+2 =>
    have t:=stepCap e l (coeff 0 c) (coeff 1 c) (show 0 < n+1 by omega)
    rw [g] at t
    rw [d n,sub_zero]
    exact t.raise (by omega)

lemma stationary (e : Budget k x) (l : Budget k f) (a : Advance x f)
    (seed : Seed x 0 0) : Budget (k+1) x := by
  have g:=saved (c:=0) e l a (by simpa using seed) (by simp)
  rwa [sub_zero] at g

lemma started (e : Budget k x) (l : Budget k f) (a : Advance x f)
    (seed : Seed x 1 0) : Budget (k+1) (x-1) := by
  apply saved e l a
  · simpa using seed
  simp

lemma flowing (e : Budget k x) (l : Budget k f) (a : Advance x f)
    (seed : Seed x 0 1) : Budget (k+1) (x-X) := by
  apply saved e l a
  · simpa using seed
  intro n
  rw [coeff_X]
  split
  · omega
  rfl

structure Free (y : Flight I (Biv K)) : Prop extends Guard y where
  ux : Budget 1 (y.u.x-1)
  uy : Budget 1 y.u.y
  uz : Budget 1 y.u.z
  mx : Budget 2 y.m.x
  my : Budget 2 (y.m.y-X)
  mz : Budget 2 y.m.z
  zx : Budget 2 (y.z.x-X)
  zy : Budget 2 y.z.y
  zz : Budget 2 y.z.z

theorem free (d : Table I K) : Free (universal d) := by
  have g:=guard d
  have t:=built d
  exact ⟨g,
    started g.u.x (g.force g.u d d.ax) t.du.x t.ux,
    stationary g.u.y (g.force g.u d d.ay) t.du.y t.uy,
    stationary g.u.z (g.force g.u d d.az) t.du.z t.uz,
    stationary g.m.x (g.force g.m d d.ax) t.dm.x t.mx,
    flowing g.m.y (g.force g.m d d.ay) t.dm.y t.my,
    stationary g.m.z (g.force g.m d d.az) t.dm.z t.mz,
    flowing g.z.x (g.force g.z d d.ax) t.dz.x t.zx,
    stationary g.z.y (g.force g.z d d.ay) t.dz.y t.zy,
    stationary g.z.z (g.force g.z d d.az) t.dz.z t.zz⟩

end

end LineGrain
