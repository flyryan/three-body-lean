module

public import LineVary.Jet

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [CommRing A] [CommRing K]
variable {I : Type} {d : Table I A} {y : Flight I A}
  {r w : A} {q : Pair A K}

lemma up_start (q : Pair A K) (g : Start y 1) : Start (move q.up y) 1 := by
  constructor
  · change Seed (q.up y.u.x) _ _
    simp [Seed,Pair.up_coeff,g.ux.1,g.ux.2]
  · change Seed (q.up y.u.y) _ _
    simp [Seed,Pair.up_coeff,g.uy.1,g.uy.2]
  · change Seed (q.up y.u.z) _ _
    simp [Seed,Pair.up_coeff,g.uz.1,g.uz.2]
  · change Seed (q.up y.m.x) _ _
    simp [Seed,Pair.up_coeff,g.mx.1,g.mx.2]
  · change Seed (q.up y.m.y) _ _
    simp [Seed,Pair.up_coeff,g.my.1,g.my.2]
  · change Seed (q.up y.m.z) _ _
    simp [Seed,Pair.up_coeff,g.mz.1,g.mz.2]
  · change Seed (q.up y.z.x) _ _
    simp [Seed,Pair.up_coeff,g.zx.1,g.zx.2]
  · change Seed (q.up y.z.y) _ _
    simp [Seed,Pair.up_coeff,g.zy.1,g.zy.2]
  · change Seed (q.up y.z.z) _ _
    simp [Seed,Pair.up_coeff,g.zz.1,g.zz.2]
  · intro i
    change coeff 0 (q.up (y.f i))=1
    rw [Pair.up_coeff,g.f,map_one]

lemma diff_start (q : Pair A K) (g : Start y 1) : Start (move q.diff y) 0 := by
  constructor
  · change Seed (q.diff y.u.x) _ _
    simp [Seed,Pair.diff_coeff,g.ux.1,g.ux.2]
  · change Seed (q.diff y.u.y) _ _
    simp [Seed,Pair.diff_coeff,g.uy.1,g.uy.2]
  · change Seed (q.diff y.u.z) _ _
    simp [Seed,Pair.diff_coeff,g.uz.1,g.uz.2]
  · change Seed (q.diff y.m.x) _ _
    simp [Seed,Pair.diff_coeff,g.mx.1,g.mx.2]
  · change Seed (q.diff y.m.y) _ _
    simp [Seed,Pair.diff_coeff,g.my.1,g.my.2]
  · change Seed (q.diff y.m.z) _ _
    simp [Seed,Pair.diff_coeff,g.mz.1,g.mz.2]
  · change Seed (q.diff y.z.x) _ _
    simp [Seed,Pair.diff_coeff,g.zx.1,g.zx.2]
  · change Seed (q.diff y.z.y) _ _
    simp [Seed,Pair.diff_coeff,g.zy.1,g.zy.2]
  · change Seed (q.diff y.z.z) _ _
    simp [Seed,Pair.diff_coeff,g.zz.1,g.zz.2]
  · intro i
    change coeff 0 (q.diff (y.f i))=0
    rw [Pair.diff_coeff,g.f,q.one]

end

end LineVary
