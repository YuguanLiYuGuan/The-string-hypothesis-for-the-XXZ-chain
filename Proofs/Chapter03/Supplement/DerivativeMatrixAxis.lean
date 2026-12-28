import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
import AFNPairAxis
import AFNRing
import AFNWeights

set_option maxHeartbeats 1150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp (Aux)
open StringsIX.Resonance.Opp.General (scale scale_cast)
open AxPass (localF scalarF passR ringR ringCost lOpen rOpen)

namespace CompactSplit

theorem norm_split_isotropic (per : Bool) (β : ℝ) {D : ℕ} (hD : 2 ≤ D) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ (L N : ℕ) (V : Frame L N) (f : Values L N) (q : Coeff L N), FixedZ per L N 0 1 a g V f q →
      ∀ i : Sector L N,
      ‖(fusedT (ends per a g) id (fun _ => 1) 1 L (f i)) 0 D (shiftD 1 0 D ζ) * deriv ((fusedT (ends per a g) id (fun _ => 1) 1 L (f i)) 1 (D+1)) (shiftD 1 0 D ζ) /
        ((ends per a g).h id (fun _ => 1) Complex.I L 0 (shiftD 1 0 D ζ) * (ends per a g).h id (fun _ => 1) Complex.I L D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C ∧
      ‖deriv ((fusedT (ends per a g) id (fun _ => 1) 1 L (f i)) 0 D) (shiftD 1 0 D ζ) * (fusedT (ends per a g) id (fun _ => 1) 1 L (f i)) 1 (D+1) (shiftD 1 0 D ζ) /
        ((ends per a g).h id (fun _ => 1) Complex.I L 0 (shiftD 1 0 D ζ) * (ends per a g).h id (fun _ => 1) Complex.I L D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C := by
  obtain ⟨W,hW,hWU,hh⟩ := row per β (T:=1) (t:=1) (φ:=0) (ε:=1) (D:=D)
    differentiable_id (differentiable_const (1:ℂ))
    (Q₀:=Qline fun i : Fin 0 => i.elim0) (geo_line ⟨1, fun i => i.elim0⟩) (fun ζ hζ => strip_line hD hζ)
    (by omega) hK hKU
  obtain ⟨M,hM⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,hB⟩ := rat_pair per β M hW hWU
  obtain ⟨C,hC⟩ := hh B
  refine ⟨C,?_⟩
  intro a g hag ζ hζ L N V f q h
  have hr : ∀ L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)), ∃ (r : Fin ((ends per a g).r * x.1.m L) → OnePoint ℂ) (C : ℂ),
      C ≠ 0 ∧ ∀ w, Bax.poly id (fun _ => 1) (x.1.q L x.2) (ends per a g) w = C * Qline r w :=
    fun L x => Bax.roots_line (ends per a g) ((x.1.fixed L).solves_rat x.2).ne
  choose r C₀ hC₀ hr using hr
  have e1 : ((1:ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have key := hC a g hag (Q:=fun L x => Qline (r L x))
    (F:=fun L (x : Σ F : Fam per 0 1 a g, Sector L (F.m L)) => (fusedT (ends per a g) id (fun _ => 1) 1 L (x.1.f L x.2)))
    (by rw [e1]; exact fun L x => ((x.1.fixed L).solves_rat x.2).hol_line (hC₀ L x) (hr L x))
  rw [e1] at key
  have hh' := key (by
    intro v hv n x
    rw [hM]
    have H := hB a g hag v hv n x
    rw [(quot_wron_rat per M n a g _ v).1]
    rw [← (quot_wron_rat per M n a g _ v).2, ends_r per a g n, Complex.ofReal_natCast] at H
    exact H)
  exact of_fam (Or.inl (map_zero _)) (fun τ =>
    ‖(fusedT (ends per a g) id (fun _ => 1) 1 L (τ)) 0 D (shiftD 1 0 D ζ) * deriv ((fusedT (ends per a g) id (fun _ => 1) 1 L (τ)) 1 (D+1)) (shiftD 1 0 D ζ) /
      ((ends per a g).h id (fun _ => 1) Complex.I L 0 (shiftD 1 0 D ζ) * (ends per a g).h id (fun _ => 1) Complex.I L D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C ∧
    ‖deriv ((fusedT (ends per a g) id (fun _ => 1) 1 L (τ)) 0 D) (shiftD 1 0 D ζ) * (fusedT (ends per a g) id (fun _ => 1) 1 L (τ)) 1 (D+1) (shiftD 1 0 D ζ) /
      ((ends per a g).h id (fun _ => 1) Complex.I L 0 (shiftD 1 0 D ζ) * (ends per a g).h id (fun _ => 1) Complex.I L D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C)
    (fun F i => hh' ζ hζ L ⟨F,i⟩) h

theorem norm_matrix_isotropic (per : Bool) (β : ℝ) {D : ℕ} (hD : 2 ≤ D) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines 1 {0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ (L : ℕ) (V : ∀ N, Frame L N) (f : ∀ N, Values L N) (q : ∀ N, Coeff L N),
      (∀ N, FixedZ per L N 0 1 a g (V N) (f N) (q N)) → ∀ X Y : Product.Physical L,
      HasEigen V (fun N i => (fusedT (ends per a g) id (fun _ => 1) 1 L (f N i)) 0 D (shiftD 1 0 D ζ) * deriv ((fusedT (ends per a g) id (fun _ => 1) 1 L (f N i)) 1 (D+1)) (shiftD 1 0 D ζ) /
        ((ends per a g).h id (fun _ => 1) Complex.I L 0 (shiftD 1 0 D ζ) * (ends per a g).h id (fun _ => 1) Complex.I L D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)) X →
      HasEigen V (fun N i => deriv ((fusedT (ends per a g) id (fun _ => 1) 1 L (f N i)) 0 D) (shiftD 1 0 D ζ) * (fusedT (ends per a g) id (fun _ => 1) 1 L (f N i)) 1 (D+1) (shiftD 1 0 D ζ) /
        ((ends per a g).h id (fun _ => 1) Complex.I L 0 (shiftD 1 0 D ζ) * (ends per a g).h id (fun _ => 1) Complex.I L D (shiftD 1 0 D ζ)) / (((ends per a g).r * L : ℕ) : ℂ)) Y → ‖X‖ ≤ C ∧ ‖Y‖ ≤ C := by
  obtain ⟨C, hC⟩ := norm_split_isotropic per β hD hK hKU
  exact ⟨C, fun a g hag ζ hζ L V f q h X Y hX hY =>
    ⟨norm_of_sectors (fun N i => (hC a g hag ζ hζ L N (V N) (f N) (q N) (h N) i).1) hX,
      norm_of_sectors (fun N i => (hC a g hag ζ hζ L N (V N) (f N) (q N) (h N) i).2) hY⟩⟩

#print axioms norm_split_isotropic
#print axioms norm_matrix_isotropic

theorem norm_split_easyAxis (per : Bool) (β : ℝ) {Δ : ℝ} (hΔ : 1 < Δ) {D : ℕ} (hD : 2 ≤ D) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ (L N : ℕ) (V : Frame L N) (f : Values L N) (q : Coeff L N),
      FixedZ per L N Complex.I (Real.arcosh Δ) a g V f q → ∀ i : Sector L N,
      ‖(fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f i)) 0 D (shiftD (Real.arcosh Δ) 0 D ζ) * deriv ((fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f i)) 1 (D+1)) (shiftD (Real.arcosh Δ) 0 D ζ) / ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 (shiftD (Real.arcosh Δ) 0 D ζ) * (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D (shiftD (Real.arcosh Δ) 0 D ζ)) /
        (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C ∧
      ‖deriv ((fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f i)) 0 D) (shiftD (Real.arcosh Δ) 0 D ζ) * (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f i)) 1 (D+1) (shiftD (Real.arcosh Δ) 0 D ζ) / ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 (shiftD (Real.arcosh Δ) 0 D ζ) * (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D (shiftD (Real.arcosh Δ) 0 D ζ)) /
        (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C := by
  obtain ⟨W,hW,hWU,hh⟩ := row per β (T:=(Real.arcosh Δ)) (t:=(Real.arcosh Δ)) (φ:=0) (ε:=1) (D:=D)
    Complex.differentiable_sin Complex.differentiable_cos
    (Q₀ := Qcirc fun i : Fin 0 => i.elim0) (geo_circ _ ⟨1, fun i => i.elim0⟩) (fun ζ hζ => strip_circ hD hζ)
    (by omega) hK hKU
  obtain ⟨M,hM⟩ := Nat.exists_eq_add_of_le' hD
  obtain ⟨B,hB⟩ := sin_pair per β (Real.arcosh_pos hΔ) M hW hWU
  obtain ⟨C,hC⟩ := hh B
  refine ⟨C,?_⟩
  intro a g hag ζ hζ L N V f q h
  have hr : ∀ L (x : Σ F : Fam per Complex.I (Real.arcosh Δ) a g, Sector L (F.m L)),
      ∃ (r : Fin ((ends per a g).r * x.1.m L) → ℂ ⊕ Bool) (C : ℂ), C ≠ 0 ∧
        ∀ w, Bax.poly Complex.sin Complex.cos (x.1.q L x.2) (ends per a g) w = C * Qcirc r w :=
    fun L x => Bax.roots_circ (ends per a g) ((x.1.fixed L).solves_sin x.2).ne
  choose r C₀ hC₀ hr using hr
  have key := hC a g hag (Q:=fun L x => Qcirc (r L x))
    (F:=fun L (x : Σ F : Fam per Complex.I (Real.arcosh Δ) a g, Sector L (F.m L)) => (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (x.1.f L x.2)))
    (fun L x => ((x.1.fixed L).solves_sin x.2).hol_circ (hC₀ L x) (hr L x))

  have hh' := key (by
    intro v hv n x
    rw [hM]
    have H := hB a g hag v hv n x
    rw [(quot_wron_sin per M n (Real.arcosh Δ) a g _ v).1]
    rw [← (quot_wron_sin per M n (Real.arcosh Δ) a g _ v).2, ends_r per a g n, Complex.ofReal_natCast] at H
    exact H)
  exact of_fam (Or.inr Complex.conj_I) (fun τ =>
    ‖(fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (τ)) 0 D (shiftD (Real.arcosh Δ) 0 D ζ) * deriv ((fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (τ)) 1 (D+1)) (shiftD (Real.arcosh Δ) 0 D ζ) / ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 (shiftD (Real.arcosh Δ) 0 D ζ) * (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D (shiftD (Real.arcosh Δ) 0 D ζ)) /
      (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C ∧
    ‖deriv ((fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (τ)) 0 D) (shiftD (Real.arcosh Δ) 0 D ζ) * (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (τ)) 1 (D+1) (shiftD (Real.arcosh Δ) 0 D ζ) / ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 (shiftD (Real.arcosh Δ) 0 D ζ) * (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D (shiftD (Real.arcosh Δ) 0 D ζ)) /
      (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C)
    (fun F i => hh' ζ hζ L ⟨F,i⟩) h

theorem norm_matrix_easyAxis (per : Bool) (β : ℝ) {Δ : ℝ} (hΔ : 1 < Δ) {D : ℕ} (hD : 2 ≤ D) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (Real.arcosh Δ) {x | Real.sin x = 0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ (L : ℕ) (V : ∀ N, Frame L N) (f : ∀ N, Values L N) (q : ∀ N, Coeff L N),
      (∀ N, FixedZ per L N Complex.I (Real.arcosh Δ) a g (V N) (f N) (q N)) → ∀ X Y : Product.Physical L,
      HasEigen V (fun N i => (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f N i)) 0 D (shiftD (Real.arcosh Δ) 0 D ζ) * deriv ((fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f N i)) 1 (D+1)) (shiftD (Real.arcosh Δ) 0 D ζ) / ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 (shiftD (Real.arcosh Δ) 0 D ζ) * (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D (shiftD (Real.arcosh Δ) 0 D ζ)) /
        (((ends per a g).r * L : ℕ) : ℂ)) X →
      HasEigen V (fun N i => deriv ((fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f N i)) 0 D) (shiftD (Real.arcosh Δ) 0 D ζ) * (fusedT (ends per a g) Complex.sin Complex.cos (Real.arcosh Δ) L (f N i)) 1 (D+1) (shiftD (Real.arcosh Δ) 0 D ζ) / ((ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L 0 (shiftD (Real.arcosh Δ) 0 D ζ) * (ends per a g).h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L D (shiftD (Real.arcosh Δ) 0 D ζ)) /
        (((ends per a g).r * L : ℕ) : ℂ)) Y → ‖X‖ ≤ C ∧ ‖Y‖ ≤ C := by
  obtain ⟨C, hC⟩ := norm_split_easyAxis per β hΔ hD hK hKU
  exact ⟨C, fun a g hag ζ hζ L V f q h X Y hX hY =>
    ⟨norm_of_sectors (fun N i => (hC a g hag ζ hζ L N (V N) (f N) (q N) (h N) i).1) hX,
      norm_of_sectors (fun N i => (hC a g hag ζ hζ L N (V N) (f N) (q N) (h N) i).2) hY⟩⟩

#print axioms norm_split_easyAxis
#print axioms norm_matrix_easyAxis
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
