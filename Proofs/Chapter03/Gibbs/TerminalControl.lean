import AnnalsGibbs.GibbsResult
import AnnalsGibbs.ReorderInterior
import AnnalsGibbs.ReorderLast

/-! At the last level both passes of the shorter auxiliary chain are
needed. First bound either pass in operator norm. For the second pass
use the Gibbs estimate and then condition on particle number. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Product
open scoped Real Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm Inversion.Reorder
set_option maxHeartbeats 2400000

theorem remove_phase {n : ℕ} (A : Physical n) (q : ℕ) (σ : Equiv.Perm (Fin n)) :
    ‖A‖ ≤ ‖A * diagonal q σ‖ := by
  let e := fun y => (phase q (words σ y))⁻¹
  have he : ‖Matrix.diagonal e‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y => by simp [e,phase_norm]
  have h : A * diagonal q σ * Matrix.diagonal e = A := by
    ext x y
    rw [diagonal,Matrix.mul_diagonal,Matrix.mul_diagonal]
    have hne : phase q (words σ y) ≠ 0 := norm_pos_iff.mp (by rw [phase_norm];norm_num)
    exact mul_inv_cancel_right₀ hne _
  calc
    ‖A‖ = ‖A * diagonal q σ * Matrix.diagonal e‖ := congrArg norm h.symm
    _ ≤ ‖A * diagonal q σ‖ * ‖Matrix.diagonal e‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) he

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
  {M q : ℕ} {b : Bool} {α : ℝ} {x y : X → ℝ}

theorem row_bound (ha : (M+2:ℝ)*α = q*π)
    (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Admissible (M+1) b α (y z)) (hne : ∀ z, x z ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ z n (σ : Equiv.Perm (Fin n)) (i j : Fin (M+1)),
      ‖lastPass M (anisotropy α) (point (M+1) b α (x z) (y z)) σ i j‖ ≤ B := by
  by_cases hX : Nonempty X
  swap
  · exact ⟨1,one_pos,fun z => False.elim (hX ⟨z⟩)⟩
  let z₀ : X := Classical.choice hX
  have hp : ScalarQuotient.Interior (M+1) (anisotropy α) := Recovery.interior_nonzero (h z₀).positive
  choose c hc using row_expansion ha hp
  let I := ScalarQuotient.Coord (M+1)
  obtain ⟨K,hK⟩ := (Set.finite_range (fun u : Fin (M+1) × I => ‖c u.1 u.2‖)).bddAbove
  let H := |K| + 1
  have hH : 0 < H := by unfold H; positivity
  have hcoeff (j : Fin (M+1)) (k : I) : ‖c j k‖ ≤ H :=
    (hK (Set.mem_range_self (j,k))).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
  have hD : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨ScalarQuotient.offDiagonal M⟩
  obtain ⟨B,hB,hb⟩ := interior_compact (a:=fun _ => α) continuous_const hx hy h hne
  refine ⟨Fintype.card I * (H * B),by positivity,?_⟩
  intro z n σ i j
  let v := point (M+1) b α (x z) (y z)
  have hv : v.re ≠ 0 := Admissible.real_ne _ _ _ _ (hne z)
  have hi : (anisotropy α).re = 0 := by simp [anisotropy]
  have hs : Spin.S (anisotropy α) v (M+1) ≠ 0 := sinh_off (by simp [hi,hv])
  have he := hc j v (sinh_off hv) hs n σ i
  apply (remove_phase _ q σ).trans
  rw [lastPass,he]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_smul]
  have hOp := (le_add_of_nonneg_left (norm_nonneg _)).trans (hb z n σ 0 0 0 0 (output i) k)
  exact mul_le_mul (hcoeff j k) hOp (norm_nonneg _) hH.le

#print axioms remove_phase
#print axioms row_bound
end XXZ.AnnalsGibbs.Terminal

namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Filter WithLp Inversion Inversion.Reorder
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.MetricForm.Line
set_option maxHeartbeats 1100000

variable {T Z : Type} [TopologicalSpace T] [CompactSpace T]
  [TopologicalSpace Z] [CompactSpace Z] {M : ℕ}
  {C B σ : ℝ}
  {I : ℕ → Type} [∀ L, Fintype (I L)] [∀ L, Nonempty (I L)]
  {e : ∀ L, I L → ℝ} {x : ∀ L, I L → Reorder.State L}
  {P : ∀ L, I L → ℂ → ℂ} {U : Set ℂ} {u : U → T} {z : ℕ → Z}
  {K : Product.State} {H : Z → Product.State} {m : ℕ → ℕ} {v : ℕ → ℝ}

open Product.PassNorm

theorem control_last {α : ℝ} {q : ℕ} {c : ℕ → ℝ} {b : Bool} {r y : T → ℝ}
    {a : ℂ → Weight M} {W : ℝ} {w : ℂ → ℂ}
    (ha : (M+2:ℝ)*α = q*Real.pi)
    (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop, LocalCut (H (z L) L) (K L) B)
    (hσ : 0 < σ) (hvar : Tendsto v atTop (𝓝 σ))
    (hclt : Tendsto (fun L => mass (m L) (H (z L) L) *
      Real.sqrt (2 * Real.pi * (L:ℝ) * v L)) atTop (𝓝 1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i, K L *ᵥ ofLp (x L i) = ((e L i + c L : ℝ):ℂ) • ofLp (x L i))
    (hx : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U)
    (hw : ∀ s : U, w s = point (M+1) b α (r (u s)) (y (u s)))
    (hW : 0 ≤ W) (hwgt : ∀ z ∈ U, ∀ i j, ‖a z i j‖ ≤ W)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (heig : ∀ᶠ L in atTop, ∀ s ∈ U, ∀ i,
      op (lastMatrix L (anisotropy α) (w s) (a s)) (x L i) = P L i s • x L i) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) P U γ := by
  obtain ⟨A,hA,hleft⟩ := Terminal.row_bound ha hr hy h hne
  obtain ⟨B',γ,hB,hγ,hright⟩ := terminal_chain ha hr hy h hne hc hh hcut ht
  let D := (Real.exp (uniformCost B/2)^2)^2
  have hD : 0 < D := by unfold D; positivity
  have hcomp : ∀ᶠ L in atTop, state (K L) ≤ (D:ℂ) • state (H (z L) L) ∧
      state (H (z L) L) ≤ (D:ℂ) • state (K L) := by
    filter_upwards [hk,hb] with L hK hl
    have hF := half_comparison _ _ hl.bound
    exact relative_bound (half_sq hK) (half_sq (hh _ _))
      (partition_pos hK) (partition_pos (hh _ _)) (relative_boundary _ _ hF.1 hF.2)
  obtain ⟨δ,hδ,hq⟩ := lower_mass (H:=fun L => H (z L) L) hσ hvar hclt hD
    (hcomp.mono fun _ hL => hL.2)
  refine ⟨γ/2,last_control (η:=fun _ => anisotropy α) (B:=Real.sqrt (D/δ)*B') ho
    (fun L => boltzmann_nonneg _) (fun L => sum_boltzmann _) hx hA.le
    (by positivity) hW hγ hf heig hwgt ?_ ?_⟩
  · refine Eventually.of_forall fun L s hs i j => ?_
    rw [hw ⟨s,hs⟩]
    exact hleft (u ⟨s,hs⟩) L _ i j
  filter_upwards [hk,hcomp,hq,hp,he] with L hK hL hq' hP hE
  have hcond := conditional hK hP hE (hx L)
  rw [boltzmann_shift] at hcond
  have hpos := Matrix.le_iff.mp (hcond.trans hL.1)
  rw [← root_eq _ (hh _ _)] at hpos
  intro s hs i j
  rw [hw ⟨s,hs⟩]
  exact conditional_moment hD.le hδ hq'.1 hq'.2 hpos
    ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (hright (u ⟨s,hs⟩) (z L) L false i j))

theorem terminal_cycle {X : ∀ L, I L → ℂ → ℂ}
    {d : T → Data (M+1) (M+1)} {ω : ∀ L, I L → ℂ} {f g : T → ℂ}
    {α : ℝ} {q : ℕ} {c : ℕ → ℝ} {b : Bool} {r y : T → ℝ}
    {a : ℂ → Weight M} {W : ℝ} {w : ℂ → ℂ}
    (ha : (M+2:ℝ)*α = q*Real.pi)
    (hr : Continuous r) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b α (y t)) (hne : ∀ t, r t ≠ 0)
    (hc : ∀ n, Continuous fun s => H s n)
    (hh : ∀ s n, IsSelfAdjoint (H s n))
    (hcut : ∀ s o n k, LocalCut (splitExponent o (H s n) (H s k)) (H s (n+k)) C)
    (ht : ∀ s o k, 0 < k → Clustering (H s) o k)
    (hk : ∀ᶠ L in atTop, IsSelfAdjoint (K L))
    (hb : ∀ᶠ L in atTop, LocalCut (H (z L) L) (K L) B)
    (hσ : 0 < σ) (hvar : Tendsto v atTop (𝓝 σ))
    (hclt : Tendsto (fun L => mass (m L) (H (z L) L) *
      Real.sqrt (2 * Real.pi * (L:ℝ) * v L)) atTop (𝓝 1))
    (hp : ∀ᶠ L in atTop, sector L (m L) = ∑ i, ket (x L i))
    (he : ∀ᶠ L in atTop, ∀ i, K L *ᵥ ofLp (x L i) = ((e L i + c L : ℝ):ℂ) • ofLp (x L i))
    (hx : ∀ L i, ‖x L i‖ = 1)
    (ho : IsOpen U)
    (hw : ∀ s : U, w s = point (M+1) b α (r (u s)) (y (u s)))
    (hW : 0 ≤ W) (hwgt : ∀ z ∈ U, ∀ i j, ‖a z i j‖ ≤ W)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (X L i) U)
    (heig : ∀ᶠ L in atTop, ∀ s ∈ U, ∀ i,
      op (lastMatrix L (anisotropy α) (w s) (a s)) (x L i) = X L i s • x L i)
    (hd : Data.Family d) (hu : Continuous u)
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (hη : ∀ t, (d t).η = anisotropy α)
    (hv : ∀ t, (d t).v = point (M+1) b α (r t) (y t))
    (hn : Continuous f) (hm : Continuous g) (hz : ∀ t, g t ≠ 0)
    (hω : ∀ L i, ω L i ^ 2 = 1)
    (hP : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hcyc : ∀ᶠ L in atTop, ∀ i, Dense {s : U |
      (d (u s)).Cycle (x L i) (P L i s) (X L i s) (ω L i) (f (u s) / g (u s))}) :
    ∃ γ : ℝ, Control (fun L => boltzmann (e L)) X U γ ∧
      Control (fun L => boltzmann (e L)) (fun L i s => P L i s - 1) U γ := by
  obtain ⟨γ,hX⟩ := control_last ha hr hy h hne hc hh hcut ht hk hb hσ hvar hclt
    hp he hx ho hw hW hwgt hf heig
  exact ⟨γ,hX,cycle_interior hd hg (α:=fun _ => α) continuous_const hr hy h hne hη hv
    ho hu hn hm hz (fun L => boltzmann_nonneg _) hx hω hX
    (hf.mono fun L hL i => (hL i).continuousOn) hP hcyc⟩

#print axioms terminal_cycle
#print axioms control_last
end XXZ.AnnalsGibbs.Gibbs
end
