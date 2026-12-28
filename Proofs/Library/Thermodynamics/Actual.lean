import XXZ.PhaseFourSpecialInputs
import XXZ.PhaseFourSitePoints

/-! Steps 60–65. Unconditional specialization and counting on the actual chain. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

open PhaseThreeCount MeasureTheory ProbabilityTheory Measure
open scoped ENNReal


open Fixed Step65.Det

theorem responses (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    Responses n m d := by
  obtain ⟨O,H,A,B,τ,h⟩ := homogeneous_all n hm hd
  exact ⟨O,H,A,B,τ,h,h.variations hm hd⟩

theorem all_interior (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    AtInterior n m d := (responses n hm hd).interior hm hd

theorem orders (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ H A B w b j, AtNode n m d H A B w b j ∧
      (∑ i, j i) = orderSum n m ∧
      (∑ i, b i) = -(m:ℤ)*U n m ∧
      ((Step65.Det.poly n).rootMultiplicity (Step65.Angle.node m d:ℂ) : ℤ) = 2*U n m := 
  (responses n hm hd).orders hm hd

theorem joint_rank (hn : 0<n) (hm : 2 ≤ m)
    (hd : d.Coprime m) {y : Limit.Point n} (hy : Counts m d y) :
    finrank ℝ (directAt n (Site.center d m)) = ∑ k ∈ range (n/m+1), t m d y k ∧
    finrank ℂ (fcAlgebra n (2*cosh (angle d m))) = ∑ k ∈ range (n/m+1), t m d y k :=
  (responses n hm hd).rank hn hm hd hy

theorem actual_rank_limit (hm : 2 ≤ m) (hd : d.Coprime m) :
    Tendsto (fun n : ℕ => (m : ℝ) * finrank ℂ (fcAlgebra n (2*cosh (angle d m))) /
      (4 * Real.cos (Real.pi / (3 * m)) ^ 2)^n) atTop (𝓝 1) :=
  rank_limit hm hd (Eventually.of_forall (fun n => responses n hm hd))

theorem frame_count (h : Homogeneous n m d O H A B τ) (hn : 0 < n) (hm : 2 ≤ m)
    (hd : d.Coprime m) :
    ∃ y : Limit.Point n, Counts m d y ∧
    (∀ i, Nat.centralBinom (level O m d i) = multiplicity O m d i) ∧
    ∀ (E : Type) [AddCommMonoid E] (w : ℕ → E),
      ∑ i, w (level O m d i) =
      ∑ k ∈ range (n/m+1), t m d y k • ((2*k).choose k • w k) :=
  statistic h hn hm hd (h.variations hm hd)

theorem actual_level_limit (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ O : ∀ n, Mat n, (∀ n, ∃ H A B τ, Homogeneous n m d (O n) H A B τ) ∧
    Tendsto (fun n => law (O n) m d) atTop
      (𝓝 (⟨gaussianReal 0 (Fibres.variance m),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  choose O H A B τ h using fun n => homogeneous_all n hm hd
  exact ⟨O,fun n => ⟨_,_,_,_,h n⟩,level_limit hm hd O (Eventually.of_forall
    fun n => ⟨_,_,_,_,h n,(h n).variations hm hd⟩)⟩

theorem determinant (n : ℕ) (he : AtPositive n) (hu : ∀ α, Pivots n α → Critical n α) :
    ∃ c : ℂ, c ≠ 0 ∧ Step65.Det.poly n = C c * Step65.Angle.corrected n := by
  refine factorization_of_critical n ?_ he hu
  intro m hm d hd
  have hm' := (mem_Icc.mp hm).1
  exact all_interior n hm' (Step65.Angle.valid hm' hd).2.2.symm

end XXZ.Step61.Specialize
