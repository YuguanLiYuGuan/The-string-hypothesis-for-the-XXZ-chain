import XXZ.PhaseThreePrimitiveGerm
import XXZ.PhaseThreePrimitiveWindows
import XXZ.PhaseThreePrimitiveRoots

/-! Adapted from FusionPhysicalAllRadialSeed.near (Lean 4.19).
Work simultaneously on every column, so the change of parameter u^D=q,
the subsequence, and the eventual root representations are compatible
with the labels of one physical frame. No simplicity is required. -/

noncomputable section
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 FusionPhysicalFrozenRows

variable {n : ℕ}

theorem common_layers (p : ℕ → Frame n)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) :
    ∃ (D : ℕ) (u : ℕ → ℂ) (φ : ℕ → ℕ)
      (f : Word n → Fin (2*n) → ℤ) (b : Word n → Fin (2*n) → ℂ),
      0 < D ∧ StrictMono φ ∧ Tendsto u atTop (𝓝 0) ∧
      (∀ i, u i ^ D = (p (φ i)).q) ∧ (∀ a j, b a j ≠ 0) ∧
      ∀ a, Nonempty (Germ atTop u (fun i => FcWronskian.A n ((p (φ i)).line a).w)
        (f a) (b a)) := by
  classical
  obtain ⟨D,pD,E,K,pK,wins⟩ := FusionPolynomialRootScales.windows _ (spectralMatrix_det_ne n)
  choose u coord using fun i => IsAlgClosed.exists_pow_nat_eq (p i).q pD
  have nu (i : ℕ) : u i ≠ 0 := by
    intro h
    apply (p i).q_ne
    rw [← coord,h,zero_pow pD.ne']
  have lim : Tendsto u atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hq.norm.eventually (gt_mem_nhds
      (show ‖(0:ℂ)‖ < ε^D by rw [norm_zero]; positivity))] with i hi
    rw [dist_zero_right,← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le pD.ne',← norm_pow,coord]
    exact hi
  choose v hv hn using fun i a => numbered_baxter ((p i).line a)
  let I := Word n × Fin (2*n)
  let Fits (i : ℕ) (f : I → ℤ) := ∀ r : I, f r ∈ E ∧ K⁻¹ ≤ ‖v i r.1 r.2 / u i ^ f r‖ ∧
    ‖v i r.1 r.2 / u i ^ f r‖ ≤ K
  have ok : ∀ᶠ i in atTop, ∃ f : I → ℤ, Fits i f := by
    filter_upwards [lim.eventually wins] with i hi
    have test (r : I) : ∃ e ∈ E, K⁻¹ ≤ ‖v i r.1 r.2 / u i ^ e‖ ∧
        ‖v i r.1 r.2 / u i ^ e‖ ≤ K := by
      apply hi (nu i) _ (hn i r.1 r.2).1
      rw [coord,← Frame.q_eq (p i) r.1]
      exact (hn i r.1 r.2).2
    choose f he hb using test
    exact ⟨f,fun r => ⟨he r,hb r⟩⟩
  let ex (i : ℕ) : I → ℤ := if h : ∃ f : I → ℤ, Fits i f then h.choose else fun _ => 0
  let x (i : ℕ) (r : I) : ℤ × ℂ := (ex i r,v i r.1 r.2 / u i ^ ex i r)
  let ann := {z : ℂ | K⁻¹ ≤ ‖z‖} ∩ Metric.closedBall (0:ℂ) K
  have ca : IsCompact ann :=
    (isCompact_closedBall (0:ℂ) K).inter_left (isClosed_le continuous_const continuous_norm)
  let box : Set (I → ℤ × ℂ) := Set.univ.pi fun _ => (E : Set ℤ) ×ˢ ann
  have cp : IsCompact box :=
    isCompact_univ_pi fun _ : I => E.finite_toSet.isCompact.prod ca
  have inside : ∀ᶠ i in atTop, x i ∈ box := by
    filter_upwards [ok] with i hi
    intro r _
    have h : Fits i (ex i) := by simpa only [ex,dite_eq_left hi] using hi.choose_spec
    exact ⟨(h r).1,(h r).2.1,mem_closedBall_zero_iff.mpr (h r).2.2⟩
  obtain ⟨y,hy,φ,hφ,hlim⟩ := cp.tendsto_subseq' inside.frequently
  let f (a : Word n) (j : Fin (2*n)) := (y (a,j)).1
  let b (a : Word n) (j : Fin (2*n)) := (y (a,j)).2
  have fixed : ∀ᶠ i in atTop, ∀ r, ex (φ i) r = (y r).1 := by
    apply eventually_all.mpr
    intro r
    have h : Tendsto (fun i => ex (φ i) r) atTop (𝓝 (y r).1) :=
      (continuous_fst.tendsto (y r)).comp (tendsto_pi_nhds.mp hlim r)
    exact h.eventually (by change {z : ℤ | z = (y r).1} ∈ 𝓝 (y r).1; simp [nhds_discrete])
  refine ⟨D,u ∘ φ,φ,f,b,pD,hφ,lim.comp hφ.tendsto_atTop,fun i => coord (φ i),?_,?_⟩
  · exact fun a j => norm_pos_iff.mp ((inv_pos.mpr pK).trans_le
      (hy (a,j) (Set.mem_univ _)).2.1)
  intro a
  refine ⟨⟨fun i j => (x (φ i) (a,j)).2,?_,?_⟩⟩
  · filter_upwards [fixed] with i hi z
    rw [show (FcWronskian.A n ((p (φ i)).line a).w).eval z = _ from hv (φ i) a z]
    apply prod_congr rfl
    intro j _
    simp only [x,Function.comp_apply,hi,f,mul_div_cancel₀ _ (zpow_ne_zero _ (nu _))]
  · exact fun j => (continuous_snd.tendsto (y (a,j))).comp (tendsto_pi_nhds.mp hlim (a,j))

end XXZ.Step61.Fixed.Comparison
