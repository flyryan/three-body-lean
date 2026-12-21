module

public import LineCluster.Test

@[expose] public section
namespace LineCluster
noncomputable section
open scoped Matrix Classical
open Four LineCensus LineBalance Set Filter Topology
variable {m : Label→ℝ} {a b c d : ℝ}


/-- At the endpoint both end particles can be regarded as test
particles outside a central equal pair. No zero mass is used below. -/
def quintic (r : ℝ) := 2+5*r+4*r^2-r^3-2*r^4-r^5

def score (r : ℝ) := 2/r^2+5/r+4-r-2*r^2-r^3

lemma convert_score (x : 0<a) : score a=quintic a/a^2 := by
  unfold score quintic
  field_simp

lemma formula (x : 0<a) (y : 0<b) :
    margin a b=score (b/a)/(a*(1+b/a)^2) := by
  unfold margin gain
  rw [radial_pos x,radial_pos y,radial_pos (add_pos y x)]
  unfold score
  field_simp
  ring

lemma falling (x : 0<a) (h : a<b) : score b<score a := by
  have u := one_div_lt_one_div_of_lt x h
  have v := pow_lt_pow_left₀ h x.le (by decide : 2≠0)
  have w := one_div_lt_one_div_of_lt (sq_pos_of_pos x) v
  have k := pow_lt_pow_left₀ h x.le (by decide : 3≠0)
  unfold score
  rw [show 2/b^2=2*(1/b^2) by ring,show 5/b=5*(1/b) by ring,
      show 2/a^2=2*(1/a^2) by ring,show 5/a=5*(1/a) by ring]
  linarith

def Cut (r : ℝ) := 0<r ∧ quintic r=0

lemma Cut.zero {r : ℝ} (e : Cut r) : score r=0 := by
  rw [convert_score e.1,e.2,zero_div]

lemma Cut.unique {r s : ℝ} (e : Cut r) (f : Cut s) : r=s := by
  rcases lt_trichotomy r s with h|h|h
  · exact (ne_of_lt (falling e.1 h) (f.zero.trans e.zero.symm)).elim
  · exact h
  exact (ne_of_lt (falling f.1 h) (e.zero.trans f.zero.symm)).elim

theorem bracket : ∃ r : ℝ, Cut r ∧ 1431831618 / 10^9<r ∧ r<1431831619 / 10^9 := by
  let l : ℝ := 1431831618 / 10^9
  let h : ℝ := 1431831619 / 10^9
  have c : Continuous quintic := by unfold quintic; fun_prop
  have p : quintic h<0 := by norm_num [h,quintic]
  have n : 0<quintic l := by norm_num [l,quintic]
  obtain ⟨r,⟨u,w⟩,v⟩:=intermediate_value_Icc' (show l≤h by norm_num [l,h])
    c.continuousOn (show (0:ℝ)∈Icc (quintic h) (quintic l) from ⟨p.le,n.le⟩)
  exact ⟨r,⟨lt_of_lt_of_le (show 0<l by norm_num [l]) u,v⟩,
    lt_of_le_of_ne u (fun t=>n.ne ((congrArg quintic t).trans v).symm),
    lt_of_le_of_ne w (fun t=>p.ne ((congrArg quintic t.symm).trans v))⟩

end

end LineCluster
