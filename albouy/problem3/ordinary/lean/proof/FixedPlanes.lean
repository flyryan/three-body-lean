import AllDistances

/-! On the zero angular level any noncollinear state already has
all four columns in its position plane. The plane remains fixed
through lineups on an ordinary interval of motion. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot}

lemma orthogonal_columns {x y p q : V ℝ} (l : x ×₃ p + y ×₃ q=0) :
    (x ×₃ y) ⋆₃ p=0 ∧ (x ×₃ y) ⋆₃ q=0 := by
  have u := congrArg (fun z => y ⋆₃ z) l
  have v := congrArg (fun z => x ⋆₃ z) l
  simp only [dot_add,dot_cycle y x,dot_cycle y y,cross_self,zero_dot,dot_zero,add_zero] at u
  simp only [dot_add,dot_cycle x x,dot_cycle x y,cross_self,zero_dot,dot_zero,zero_add] at v
  rw [cross_flip y x] at u
  refine ⟨?_,v⟩
  simp only [dot3,Pi.neg_apply] at u ⊢
  linear_combination -u

lemma spontaneous (k : r∈m.shell h 0) : Frame.inPlane (area r) r := by
  let φ := observe (relative r)
  have ang : φ ∘ m.L=0 := (read_angular k.1).trans k.2.2
  rw [L,map_addv,map_cross,map_cross] at ang
  obtain ⟨a,b⟩ := orthogonal_columns ang
  rw [←map_cross,show φ ∘ (edgeP .x ×₃ edgeP .y)=area r from read_area k.1] at a b
  apply (Frame.plane_columns k.1).mpr
  intro v t
  rw [Frame.read_dot k.1]
  change area r ⋆₃ (φ ∘ v)=0
  simp only [columns,Set.mem_insert_iff,Set.mem_singleton_iff] at t
  rcases t with rfl|rfl|rfl|rfl
  · rw [←read_area k.1,normalXY,map_cross]
    exact cross_dot_l _ _
  · rw [←read_area k.1,normalXY,map_cross]
    exact cross_dot_r _ _
  · rw [m.ve_one,map_subv,smap,smap,dot_sub,dot_mul,dot_mul,a,b,mul_zero,mul_zero,sub_zero]
  · rw [m.ve_two,map_subv,smap,smap,dot_sub,dot_mul,dot_mul,a,b,mul_zero,mul_zero,sub_zero]

lemma parallel {n : V ℝ} (k : n≠0) (q : Frame.inPlane n r) : ∃ t : ℝ, area r=t • n := by
  apply tilt_real k
  rw [area,double_cross,dot_comm,dot_comm n,q.1,q.2.1,zero_smul,zero_smul,sub_zero]

def supported (m : Data) (h : ℝ) (F : Normals) : Set Snapshot :=
  {r∈m.shell h 0 | ∃ n : V ℝ, n≠0 ∧ Frame.inPlane n r ∧ ∀ t : ℝ, eval (t • n) F=0}

lemma supports (m : Data) (h : ℝ) (F : Normals) : m.Persists (supported m h F) := by
  intro I p v w s t i j r
  have b := (m.shell_real h 0).2.1 w i j r.1
  obtain ⟨n,e,a,u⟩ := r.2
  have l := (Frame.plane_zero r.1.1 _).mp a
  exact ⟨b,n,e,(Frame.plane_zero b.1 _).mpr
    (propagation (Frame.plane_stable m _) w.project i j l),u⟩

lemma supported_eq (m : Data) (h : ℝ) (F : Normals) :
    planeMap F∈equationsOf (supported m h F) := by
  rintro _ ⟨r,v,rfl⟩
  obtain ⟨n,e,a,u⟩ := v.2
  obtain ⟨t,l⟩ := parallel e a
  rw [planeMap,RingHom.comp_apply,applyQ v.1.1,pair_eq,eval_area]
  exact (congrArg (fun x => eval x F) l).trans (u t)

lemma dense_part (s : S ⊆ m.shell h 0) (p : (equationsOf S).IsPrime)
    (n : ∃ r∈S, area r≠0) {F : Normals} (z : ∀ r∈S, ∀ t : ℝ, eval (t • area r) F=0) :
    equationsOf (supported m h F)≤equationsOf S := by
  obtain ⟨r,k,v⟩ := n
  obtain ⟨i,w⟩ := exists_coord v
  have e : normalXY i∉equationsOf S := fun a =>
    w ((congrFun (read_area (s k).1) i).symm.trans (a _ (Set.mem_image_of_mem _ k)))
  intro f t
  apply (p.mem_or_mem (show normalXY i*f∈equationsOf S from ?_)).resolve_left e
  rintro _ ⟨b,a,rfl⟩
  rw [map_mul]
  by_cases l : area b=0
  · rw [show observe (relative b) (normalXY i)=0 from
       congrFun ((read_area (s a).1).trans l) i,zero_mul]
  have u : b∈supported m h F := ⟨s a,_,l,spontaneous (s a),z _ a⟩
  rw [t _ (Set.mem_image_of_mem _ u),mul_zero]

#print axioms dense_part
end
end Three.RealPhase.Data.Restriction
