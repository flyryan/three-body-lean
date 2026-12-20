module

public import Compass.Actions

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- An involution with an orthogonal action forces every linked configuration
    to be flat. A second linked row rules out one common plane for the two. -/
def Design (σ : Equiv.Perm Label) (u : Row Label ℝ) : Prop :=
  ∃ (d : V ℝ) (e : Bool) (b : Row Label ℝ),
    Linked σ d e u ∧ Linked σ d e b ∧
    (∀ w, Linked σ d e w → Flat w) ∧
    ∀ n, row u n=0 → row b n=0 → n=0

/-- Pair exchange by a half-turn about the line joining the two fixed labels. -/
lemma single_design (a : All i j k l) (p : u i-u j≠0) (r : u k-u l≠0)
    (o : (u i-u j) ⬝ᵥ (u k-u l)=0) (s : (u k-u l) ⨯₃ bridge i j k l u=0) :
    Design (Equiv.swap i j) u := by
  obtain ⟨b,bx,by',bz⟩:=set_chords a ((u i-u j) ⨯₃ (u k-u l)) 0 0
  refine ⟨u k-u l,false,b,(single a).mpr ⟨across o,along r (cross_self _),along r s⟩,
    (single a).mpr ?_,?_,?_⟩
  · rw [bx,by',bz]
    exact ⟨across (dot_normal' _ _),along r (by simp),along r (by simp)⟩
  · intro w h
    obtain ⟨_,h₁,h₂⟩:=(single a).mp h
    obtain ⟨n,hn,dn,xn⟩:=normal_two r (w i-w j)
    exact flat_from a hn xn (radial h₁ dn) (radial h₂ dn)
  · intro n h₁ h₂
    obtain ⟨xn,yn,_⟩:=(three_normals a).mp h₁
    have h:=((three_normals a).mp h₂).1
    rw [bx] at h
    exact span p r o xn yn h

/-- Two exchanged pairs with distinct midpoints. Reflect across the plane
    normal to the common direction of the two connecting segments. -/
lemma double_design (a : All i j k l) (p : u i-u j≠0) (r : bridge i j k l u≠0)
    (o : (u i-u j) ⬝ᵥ bridge i j k l u=0) (s : (u i-u j) ⨯₃ (u k-u l)=0) :
    Design (opposite i k j l) u := by
  obtain ⟨b,bx,by',bz⟩:=set_chords a 0 0 ((u i-u j) ⨯₃ bridge i j k l u)
  refine ⟨u i-u j,true,b,(double a).mpr ⟨along p (cross_self _),along p s,
    across (by rw [dotProduct_comm,o])⟩,(double a).mpr ?_,?_,?_⟩
  · rw [bx,by',bz]
    exact ⟨along p (by simp),along p (by simp),across (dot_normal _ _)⟩
  · intro w h
    obtain ⟨h₁,h₂,_⟩:=(double a).mp h
    obtain ⟨n,hn,dn,xn⟩:=normal_two p (bridge i j k l w)
    exact flat_from a hn (radial h₁ dn) (radial h₂ dn) xn
  · intro n h₁ h₂
    obtain ⟨xn,_,wn⟩:=(three_normals a).mp h₁
    have h:=((three_normals a).mp h₂).2.2
    rw [bz] at h
    exact span p r o xn wn h

/-- Coincident midpoints give inversion, including for collinear velocities. -/
lemma center_design (a : All i j k l) (p : u i-u j≠0)
    (o : bridge i j k l u=0) : Design (opposite i k j l) u := by
  obtain ⟨f,hf,fo⟩:=normal_one (u i-u j)
  obtain ⟨b,bx,by',bz⟩:=set_chords a f ((u i-u j) ⨯₃ f) 0
  refine ⟨0,false,b,(a.mid.negative _).mpr (sub_eq_zero.mp o),
    (a.mid.negative _).mpr (sub_eq_zero.mp bz),?_,?_⟩
  · intro w h
    have wz : bridge i j k l w=0 := sub_eq_zero.mpr ((a.mid.negative w).mp h)
    by_cases h' : w i-w j=0
    · obtain ⟨n,hn,yn⟩:=normal_one (w k-w l)
      exact flat_from a hn (by rw [h',zero_dotProduct]) yn (by rw [wz,zero_dotProduct])
    obtain ⟨n,hn,xn,yn⟩:=normal_two h' (w k-w l)
    exact flat_from a hn xn yn (by rw [wz,zero_dotProduct])
  · intro n h₁ h₂
    obtain ⟨fn',gn,_⟩:=(three_normals a).mp h₂
    rw [bx] at fn'
    rw [by'] at gn
    exact span p hf fo ((three_normals a).mp h₁).1 fn' gn

end Compass
