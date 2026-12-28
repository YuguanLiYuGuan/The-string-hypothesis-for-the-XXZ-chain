import Bridge.StepsNormDerAxis
import Bridge.StepsNormDerPlane
import AFNRow
import AFNProduct
import AFNDifference
import Bridge.StepsRate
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

open Inversion.Reorder.Fusion.Selection (Fixed periodic_levels)
open Step61.Site.Fusion.Spin.MetricForm
open StringsIX.Resonance.Opp (twistW)
open StringsIX.Resonance.Opp.General (stripProduct strip_off residual residual_action open_bound periodic_bound
  start_local_bounds strip_difference stripFactor stripDen BothBounds)
variable {M : ℕ} {ph : Bool} {t δ : ℝ}

variable {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)

include h0 h1 hj hj2 in
theorem norm_split_plane (per : Bool) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (Plane.row α j).c) {0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ (L N : ℕ) (V : Frame L N) (f : Values L N) (q : Coeff L N), Fixed per L N (π*α) a g V f q →
      ∀ i : Sector L N,
      ‖(fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f i)) 0 (dimR α j) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) * deriv ((fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f i)) 1 (dimR α j + 1)) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) /
        ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) * (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (dimR α j) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C ∧
      ‖deriv ((fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f i)) 0 (dimR α j)) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) * (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f i)) 1 (dimR α j + 1) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) /
        ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) * (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (dimR α j) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ)) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C := by
  obtain ⟨k, hk⟩ := phD_int α j
  have hL := isLen_len h0 h1
  obtain ⟨W,hW,hWU,hh⟩ := CompactSplit.row per β
    (T:=π*(Plane.row α j).c) (t:=π*α) (φ:=Ang.phD α j) (D:=dimR α j)
    Complex.differentiable_sinh Complex.differentiable_cosh (ε := (-1)^k) (Q₀ := Qplane fun i : Fin 0 => i.elim0)
    (by rw [hk]; exact geo_plane (π*α) k ⟨1, fun i => i.elim0⟩) (fun ζ hζ => sinh_row hL hj hj2 hζ)
    (Nat.add_pos_left (u_pos α j hj) _) hK hKU
  obtain ⟨M,hM,hp,hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨l,hl⟩ := phase_parity α j
  have h2 : Continuous fun ζ : ℂ => ζ + (Line.phase (parityD α j) : ℂ) * Complex.I := by fun_prop
  obtain ⟨R,hR⟩ := plane_product h0 h1 hj hj2 per β hW hWU
  rw [hM,Nat.add_sub_cancel] at hR
  obtain ⟨S,hS⟩ := plane_difference per β (hW.image h2)
    (((maps_phase (parityD α j) (π * (Plane.row α j).c)).mono_left hWU).image_subset) hp hd
  obtain ⟨C,hC⟩ := hh (max R S)
  refine ⟨C,?_⟩
  intro a g hag
  have hr : ∀ L (x : Vec per (π*α) a g L), ∃ r : Fin ((ends per a g).r * x.N) → ℂ ⊕ Bool, ∃ C : ℂ, C ≠ 0 ∧ ∀ w,
      Bax.poly Complex.sinh Complex.cosh (x.q x.i) (ends per a g) w = C * Qplane r w :=
    fun L x => Bax.roots_plane (ends per a g) (fixed_solves x.fixed x.i).ne
  choose r hr using hr
  have key := hC a g hag (Q := fun L x => Qplane (r L x))
    (F := fun L (x : Vec per (π*α) a g L) => (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (x.f x.i)))
    (fun L (x : Vec per (π*α) a g L) => (Bax.Solves.plane (fixed_solves x.fixed x.i) (hr L x)).2)
  have H := key (by
    intro ζ hζ L x
    have hQ := fixed_solves x.fixed x.i
    have hp' := vec_action (M := M) x (maps_phase (parityD α j) (π * (Plane.row α j).c) (hWU hζ)).1
    have hp'' := (eigen_le (lift_unit _ _) hp').trans (hR a g hag ζ hζ L)
    have hd' := hS a g hag _ (mem_image_of_mem _ hζ) L x
    rw [diff_eq, ends_r per a g L, Complex.ofReal_natCast] at hd'
    beta_reduce
    rw [hM]
    constructor
    · rw [Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) (hQ.fused_pi 0 (M+2))
        (hQ.fused_pi 1 (M+2+1))) hl, ← prod_eq]
      exact hp''.trans (le_max_left _ _)
    · rw [Bax.shiftD_phase (Bax.wron_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) (hQ.fused_pi 0 (M+2))
        (hQ.fused_pi 1 (M+2+1))) hl]
      exact hd'.trans (le_max_right _ _))
  exact fun ζ hζ L N V f q h i => H ζ hζ L ⟨N,V,f,q,h,i⟩

include h0 h1 hj hj2 in
theorem norm_matrix_plane (per : Bool) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (Plane.row α j).c) {0}) :
    ∃ C : ℝ, ∀ a g : ℝ, Allowed per β a g → ∀ ζ ∈ K, ∀ (L : ℕ) (V : ∀ N, Frame L N) (f : ∀ N, Values L N) (q : ∀ N, Coeff L N),
      (∀ N, Fixed per L N (π*α) a g (V N) (f N) (q N)) → ∀ X Y : Product.Physical L,
      HasEigen V (fun N i => (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f N i)) 0 (dimR α j) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) * deriv ((fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f N i)) 1 (dimR α j + 1)) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) /
        ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) * (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (dimR α j) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ)) / (((ends per a g).r * L : ℕ) : ℂ)) X →
      HasEigen V (fun N i => deriv ((fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f N i)) 0 (dimR α j)) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) * (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f N i)) 1 (dimR α j + 1) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) /
        ((ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ) * (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (dimR α j) (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ)) / (((ends per a g).r * L : ℕ) : ℂ)) Y → ‖X‖ ≤ C ∧ ‖Y‖ ≤ C := by
  obtain ⟨C, hC⟩ := norm_split_plane h0 h1 hj hj2 per β hK hKU
  exact ⟨C, fun a g hag ζ hζ L V f q h X Y hX hY =>
    ⟨norm_of_sectors (fun N i => (hC a g hag ζ hζ L N (V N) (f N) (q N) (h N) i).1) hX,
      norm_of_sectors (fun N i => (hC a g hag ζ hζ L N (V N) (f N) (q N) (h N) i).2) hY⟩⟩

#print axioms norm_split_plane
#print axioms norm_matrix_plane
end CompactSplit
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
