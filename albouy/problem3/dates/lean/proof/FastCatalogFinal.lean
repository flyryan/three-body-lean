import FastCatalogEdge

/-! Exact physical conditions for the existence of an arc testing every identity at the prescribed observation rates. -/
namespace Three.FastCatalog
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead FastSeed
variable {m : Data} {n : ℕ} {S : Set Snapshot} {I : Set ℝ}
variable {c : Fin n → ℝ} {s t : ℝ} {p v : ℝ → Triple} {z : Snapshot} {F : Code n}
variable {b : Fin (n+1) → ℝ} {l r : ℝ} {x : ℝ → Block n}
variable {h : ℝ} {L N : V ℝ} {ι : Type} [Countable ι] {k : ι → ℕ}
variable {rates : ∀ i, Fin (k i) → ℝ}

open RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial

def Detects (m : Data) (S : Set Snapshot) (c : Fin n → ℝ) :=
  ∃ I p v, m.CartesianMotion I p v ∧ (0:ℝ) ∈ I ∧
    area (p 0,v 0) ≠ 0 ∧ (p 0,v 0) ∈ S ∧
    ∀ F : Sampled.Poly n,
      (∀ t ∈ Sampled.times I 0 c, Sampled.watch p v 0 c t F = 0) ↔
      ∀ t r, On S r → Sampled.point t r F = 0

theorem realize (u : m.Persists S) (a : area z ≠ 0) (q : z ∈ S)
    (k : ∃ I p v, (0:ℝ) ∈ I ∧ (p 0,v 0) = z ∧ m.CartesianMotion I p v)
    (d : Complete m S c z) : Detects m S c := by
  obtain ⟨I,p,v,j,rfl,h⟩ := k
  have x := sample h (fun _ t => u h j t q) 0 c
  refine ⟨I,p,v,h,j,a,q,?_⟩
  intro F
  exact ⟨d h j rfl F,fun w t b => w _ _ (x.stays t b)⟩

/-- Spatial comparison, on every energy, for a nonempty list. -/
theorem ordinary (m : Data) (h : ℝ) (L : V ℝ) (b : Fin (n+1) → ℝ) :
    Detects m (m.shell h L) b ↔
      L ≠ 0 ∧ (∀ i, b i ≠ 0) ∧ Function.Injective b := by
  constructor
  · rintro ⟨I,p,v,a,j,_,k,d⟩
    have e : Full (m.shell h L) (Sampled.times I 0 b) (Sampled.readings p v 0 b) :=
      fun F => (d F).mp
    exact ⟨obstruction a j k e 0,required (S:=m.shell h L) a (fun _ z => z.1) (wide_space m h L)
      (fun _ t => (m.shell_real h L).2.1 a j t k) e⟩
  rintro ⟨l,w,y⟩
  obtain ⟨_,z,k,q,j,d⟩ := LevelChart.choose
    (catalog (k:=fun _ : Unit => n+1) m h l (fun _ => b) (fun _ => w) (fun _ => y))
  have e : area z ≠ 0 := by
    intro a
    apply k.2.1
    rw [area2,map_dot,read_area q.1,a,zero_dot]
  exact realize (m.shell_real h L).2.1 e q j (d ())

/-- In a prescribed plane, the angular momentum may also be zero. -/
theorem prescribed (m : Data) (h : ℝ) (L : V ℝ) (a : N ≠ 0) (c : Fin n → ℝ) :
    Detects m (PlaneGap.slice m h L N) c ↔
      N ×₃ L = 0 ∧ (∀ i, c i ≠ 0) ∧ Function.Injective c := by
  constructor
  · rintro ⟨I,p,v,u,j,_,k,d⟩
    have l := PlaneGap.compatible.of_point a k
    have e : Full (PlaneGap.slice m h L N) (Sampled.times I 0 c) (Sampled.readings p v 0 c) :=
      fun F => (d F).mp
    exact ⟨l.2,required (S:=PlaneGap.slice m h L N) u (fun _ z => z.1.1) (wide_plane m h l)
      (fun _ t => (PlaneGap.properties m h l).1 u j t k) e⟩
  rintro ⟨b,w,y⟩
  have l : PlaneGap.compatible N L := ⟨a,b⟩
  obtain ⟨A⟩ := Frame.axes N
  obtain ⟨_,_,k,q,j,d⟩ := PlaneRead.meets l
    (plane_catalog (k:=fun _ : Unit => n) m h l A (fun _ => c) (fun _ => w) (fun _ => y))
  exact realize (PlaneGap.properties m h l).1 (PlaneRead.triangle k) q j (d ())

end
end Three.FastCatalog
