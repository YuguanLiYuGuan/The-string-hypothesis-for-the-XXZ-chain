import XXZ.PhaseThreeRamifiedIntegrality
import XXZ.PhaseThreePrimitiveLayers
import XXZ.PhaseThreePrimitiveCompanion

/-! The integer layers of every column can be taken on the very same
subsequence. This is the reparametrization part of the old Lean 4.19
FusionPhysicalRamifiedIntegrality.unramify, for the current Frame. -/

noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 FusionPhysicalFrozenRows
variable {n : ℕ}

theorem Line.satisfies (p : Line n) :
    FusionPhysicalMarkedContinuation.Equations (2*n) p.q (FcWronskian.A n p.w)
      (Fused.companion p) := by
  refine ⟨(FcWronskian.A_leading n p.w).2.1.le, fun _ h => Fused.baxter_reciprocal p h,
    Fused.physical_wronskian p, ?_⟩
  unfold Fused.companion
  rw [← map_mul]
  exact (natDegree_C_mul_le _ _).trans (centered_degree _ _)

theorem common_integer_layers (p : ℕ → Frame n)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (f : Word n → Fin (2*n) → ℤ) (b : Word n → Fin (2*n) → ℂ),
      StrictMono φ ∧ (∀ a j, b a j ≠ 0) ∧
      ∀ a, Nonempty (Germ atTop (fun i => (p (φ i)).q)
        (fun i => FcWronskian.A n ((p (φ i)).line a).w) (f a) (b a)) := by
  obtain ⟨D,u,φ,f,b,pD,hφ,hu,huq,hb,hg⟩ := common_layers p hq
  refine ⟨φ,fun a i => f a i / (D:ℤ),b,hφ,hb,?_⟩
  intro a
  obtain ⟨g⟩ := hg a
  have hq' (i : ℕ) : (u i)^(D:ℤ) = (p (φ i)).q := by rw [zpow_natCast,huq]
  have nz : ∀ᶠ i in atTop, u i ≠ 0 := by
    refine Eventually.of_forall fun i h => (p (φ i)).q_ne ?_
    rw [← huq,h,zero_pow pD.ne']
  have e : ∀ᶠ i in atTop, FusionPhysicalMarkedContinuation.Equations (2*n) ((u i)^(D:ℤ))
      (FcWronskian.A n ((p (φ i)).line a).w) (Fused.companion ((p (φ i)).line a)) := by
    refine Eventually.of_forall fun i => ?_
    rw [hq', ← Frame.q_eq _ a]
    exact Line.satisfies _
  have each (j : Fin (2*n)) : (D:ℤ) * (f a j / (D:ℤ)) = f a j :=
    Int.mul_ediv_cancel_of_dvd
      (FusionPhysicalRamifiedIntegrality.of_equations g nz hu (hb a) e (by omega) j)
  refine ⟨⟨g.roots,?_,g.leading⟩⟩
  filter_upwards [g.representation] with i hi
  intro z
  rw [hi,← hq' i]
  simp only [← zpow_mul,each]

end XXZ.Step61.Fixed.Comparison

