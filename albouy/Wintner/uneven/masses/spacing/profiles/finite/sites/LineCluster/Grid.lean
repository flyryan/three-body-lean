module

public import LineCluster.Physical

@[expose] public section
namespace LineCluster
noncomputable section
open scoped Matrix Classical
open Four LineCensus LineBalance Set Filter Topology
variable {m : Label→ℝ} {a b c d : ℝ}


open LineMirror
variable {G u v : ℝ}

lemma fixed_outer (p : ∀ i,0<m i) (g : 0<G) (x : 5≤u) (y : u≤v)
    (k : Possible u (v+2) ↔ u=v) :
    Allows G m 2 (u-2) (v+2-u) ↔ u=v ∧ PairedOrder m := by
  constructor
  · intro h
    have r:=normalized (a:=2) (m:=m) (b:=u-2) (c:=v+2-u) ⟨G,g,h⟩ (by linarith)
    rw [show last 2 (u-2) (v+2-u)=v+2 by unfold last first;ring,
      show first 2 (u-2)=u by unfold first;ring] at r
    have e:=k.mp r
    refine ⟨e,?_⟩
    rw [e,show v+2-v=2 by ring] at h
    exact ((simple p (by norm_num) (by linarith : 0<v-2) (by norm_num : (0:ℝ)<2)
      (by linarith) (by linarith)).mp ⟨G,g,h⟩).1
  rintro ⟨rfl,w⟩
  rw [show u+2-u=2 by ring]
  exact allows g p w (by norm_num) (by linarith)

theorem dense_fixed :
    ∃ D : Set ℝ, Dense D ∧ (∀ x∈D,∃ t : ℚ, (t:ℝ)=x) ∧
    ∀ x∈D,∀ y∈D,5≤x → x≤y →
      ∀ {G : ℝ} {m : Label→ℝ},0<G → (∀ i,0<m i) →
      (Allows G m 2 (x-2) (y+2-x) ↔ x=y ∧ PairedOrder m) := by
  obtain ⟨D,d,w,r⟩:=rational_set
  exact ⟨D,d,w,fun x i y j a b _ _ g p=>fixed_outer p g a b (r x i y j (by linarith))⟩

theorem integer_fixed :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ i j : ℕ,i≤j →
      ∀ {G : ℝ} {m : Label→ℝ},0<G → (∀ k,0<m k) →
      (Allows G m 2 ((n:ℝ)+d*i-2) (2+d*(j-(i:ℝ))) ↔ i=j ∧ PairedOrder m) := by
  filter_upwards [progression,eventually_ge_atTop 5] with n h a
  filter_upwards [h,eventually_gt_atTop 0] with d k e
  intro i j ij G m g p
  have l : (n:ℝ)+d*i=(n:ℝ)+d*j ↔ i=j := by
    have x : (d:ℝ)≠0:=by positivity
    simp [x]
  have w : (5:ℝ)≤n:=by exact_mod_cast a
  have f : (5:ℝ)≤n+(d:ℝ)*i:=w.trans (le_add_of_nonneg_right (by positivity))
  have u : (n:ℝ)+d*i≤(n:ℝ)+d*j := by gcongr
  have b:=fixed_outer p g f u ((k i j).trans l.symm)
  rw [l,show (n:ℝ)+d*j+2-(n+d*i)=2+d*(j-(i:ℝ)) by ring] at b
  exact b

#print axioms dense_fixed
#print axioms integer_fixed

end

end LineCluster
