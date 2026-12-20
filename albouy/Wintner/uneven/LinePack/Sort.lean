module

public import LinePack.Boundary
public import Oar.Select

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {x y l G : ℝ}

lemma arrange (f : Label→ℝ) (h : Function.Injective f) :
    ∃ π : Equiv.Perm Label, StrictMono (f ∘ π) := by
  let S:=Finset.univ.image f
  have n : S.card=4 := (Finset.card_image_of_injective _ h).trans (by simp [Four.Label])
  let ϕ := S.orderEmbOfFin n
  have p (i : Label) : ∃ j : Label,f j=ϕ i := by
    obtain ⟨j,_,v⟩:=Finset.mem_image.mp (S.orderEmbOfFin_mem n i)
    exact ⟨j,v⟩
  choose π r using p
  have k : Function.Injective π := fun i j e=>ϕ.injective
    ((r i).symm.trans ((congrArg f e).trans (r j)))
  exact ⟨Equiv.ofBijective π (Fintype.bijective_iff_injective_and_card π |>.mpr ⟨k,rfl⟩),
    fun i j e=>show f (π i)<f (π j) by rw [r,r];exact ϕ.strictMono e⟩

lemma straighten (d : Apart u) (h : Straight u) :
    ∃ (π : Equiv.Perm Label) (x y : ℝ), 2<x ∧ x<y ∧ InOrder (u ∘ π) x y := by
  obtain ⟨w,_,e⟩:=h
  choose f hf using fun i=>e i 0
  have hi : Function.Injective f := by
    intro i j p
    by_contra n
    apply d i j n
    have g : u i-u 0 = u j-u 0:=by rw [hf,hf,p]
    exact sub_left_injective g
  obtain ⟨π,r⟩:=arrange f hi
  let a (i : Label):=f (π i)-f (π 0)
  have s : StrictMono a := fun i j h=>sub_lt_sub_right (r h) _
  have z : a 0=0:=sub_self _
  have o : 0<a 1:=z ▸ s (show (0:Label)<1 by decide)
  let g (i : Label):=2*a i/a 1
  have k : StrictMono g:=fun _ _ h=>div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (s h) (by norm_num)) o
  have y : g 1=2:=by dsimp [g];field_simp
  have b : sites (g 2) (g 3)=g := by
    funext i
    fin_cases i
    · change 0=g 0
      simp [g,z]
    · exact y.symm
    · rfl
    · rfl
  refine ⟨π,g 2,g 3,y ▸ k (show (1:Label)<2 by decide),k (by decide),?_⟩
  have p (i : Label) : (u ∘ π) i - (u ∘ π) 0 = a i • w := by
    rw [Function.comp_apply,Function.comp_apply,←sub_sub_sub_cancel_right _ _ (u 0),
      hf,hf,←sub_smul]
  intro i
  rw [b,p,p,←mul_smul]
  congr 1
  unfold g
  field_simp

end LinePack
