module

public import Survey.Central
public import Compass.Criterion

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

def spread {K : Type} [CommRing K] (B : Table K) (i k l : Label) :=
  4 * B k i * B l i - (B k i+B l i-B k l)^2

lemma area (u : Row Label ℝ) (i k l : Label) :
    spread (edge u) i k l =
      4 * (((u k-u i) ⨯₃ (u l-u i)) ⬝ᵥ ((u k-u i) ⨯₃ (u l-u i))) := by
  have w : edge u k i+edge u l i-edge u k l=2*((u k-u i) ⬝ᵥ (u l-u i)) := by
    simp only [edge,sub_dotProduct,dotProduct_sub,dotProduct_comm (u l) (u k),
      dotProduct_comm (u i) (u k),dotProduct_comm (u i) (u l)]
    ring
  rw [spread,w,cross_dot_cross,dotProduct_comm (u l-u i) (u k-u i)]
  unfold edge
  ring

lemma area_iff (w : edge u=A.squares) (i k l : Label) :
    spread A.data i k l≠0 ↔ (u k-u i) ⨯₃ (u l-u i)≠0 := by
  have t : ((spread A.data i k l:ℚ):ℝ)=spread (edge u) i k l := by
    rw [w];simp [spread,Input.squares]
  rw [←Rat.cast_ne_zero (α:=ℝ),t,area]
  constructor
  · intro h e
    rw [e,zero_dotProduct,mul_zero] at h
    exact h rfl
  exact fun h=>mul_ne_zero (by norm_num) (dot_pos h).ne'

def order (i j k l : Label) :=
  i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l

instance (i j k l : Label) : Decidable (order i j k l) := by unfold order;infer_instance

lemma ordered (w : order i j k l) :
    ∃ e : Fin 4 ≃ Label,e 0=i ∧ e 1=j ∧ e 2=k ∧ e 3=l := by
  let f : Label → Label := ![i,j,k,l]
  have a : All i j k l :=⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2.1,w.2.2.2.2.2⟩
  have b : Function.Surjective f := by
    intro r
    rcases a.cases r with h|h|h|h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩
    exact ⟨3,h.symm⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp b),rfl,rfl,rfl,rfl⟩

def triple (x : Input) : Bool :=
  decide (∃ i j k l,order i j k l ∧ x.data j i=0 ∧ spread x.data i k l≠0)

lemma zero_iff (w : edge u=A.squares) (i j : Label) : A.data i j=0 ↔ u i=u j := by
  have p : A.squares i j=0 ↔ u i=u j := by rw [←w,edge_eq_zero]
  simpa only [Input.squares,Rat.cast_eq_zero] using p

theorem triple_iff (w : edge u=A.squares) : triple A=true ↔ Triangle u := by
  simp only [triple,decide_eq_true_eq,zero_iff w,area_iff w]
  constructor
  · rintro ⟨i,j,k,l,d,u,t⟩
    obtain ⟨e,a,b,c,f⟩:=ordered d
    exact ⟨e,by rwa [b,a],by rwa [c,a,f]⟩
  rintro ⟨e,d,r⟩
  refine ⟨_,_,_,_,?_,d,r⟩
  unfold order
  exact ⟨e.injective.ne (by decide),e.injective.ne (by decide),e.injective.ne (by decide),
    e.injective.ne (by decide),e.injective.ne (by decide),e.injective.ne (by decide)⟩

end Survey
