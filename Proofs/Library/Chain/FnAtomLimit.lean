import FnAtomPath

/-! The leading coefficient for the empty atom. On the right it is
nonzero by evaluation of the principal eigenvector. On the left we
apply the positive dual eigenvector to powers of the atom. At zero
coupling the left endpoint itself is a dual eigenvector.
We use Mathlib's continuous linear maps, limits and norms (v4.36.0,
leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Apache-2.0) and the approximation from StringsIX.ClusterIXSpectral. -/
noncomputable section
open MeasureTheory Filter
open scoped Classical Topology
namespace XXZ.AnnalsGibbs.Original.Insertion.EmptySite
open Gibbs.Centered.Cluster
set_option maxHeartbeats 1300000

variable {b Δ z : ℝ} {u : H} {ψ : StrongDual ℂ H}

theorem on_right (h : PerronData b Δ z u ψ) : readBase u ≠ 0 := by
  obtain ⟨he,_,_,_,hl,_⟩ := h
  rw [readBase_apply]
  by_cases hb : b = 0
  · subst b
    rw [Complex.ofReal_zero] at he
    have h₀ : oneStep 0 Δ z u (base false) = leftEnd 0 z u := by
      rw [leftEnd_atoms]
      exact (at_atom (mass_base false) (oneStep_ae 0 Δ z u)).trans
        ((row_zero_site Δ z u (atom false)).trans (row_empty z (u ∘ tripleOf) (atom false) rfl))
    rw [he,at_atom (mass_base false) (Lp.coeFn_smul _ _),Pi.smul_apply,smul_eq_mul] at h₀
    exact fun hz => hl (by rw [← h₀,hz,mul_zero])
  have hu : u ≠ 0 := fun hz => hl (by rw [hz,map_zero])
  exact (untwisted (access hb Δ z) hu he (by rw [Complex.norm_real]; exact Real.le_norm_self _)).2

theorem on_left (b Δ z : ℝ) : ∃ φ : StrongDual ℂ H, φ delta ≠ 0 ∧
    ∀ x, φ (oneStep b Δ z x) = (lambda b Δ z : ℂ) * φ x := by
  by_cases hb : b = 0
  · subst b
    refine ⟨leftEnd 0 z,?_,?_⟩
    · apply leftEnd_ne _ _ (deltaPath_pos false)
      rw [at_atom (mass_base false) (deltaPath_ae false)]
      simp [unitPath]
    · rw [Complex.ofReal_zero]
      exact left_zero_eigen Δ z
  obtain ⟨φ,hn,hp,hl⟩ := (principal_real b Δ z).2.1
  refine ⟨RealPart.extend φ,?_,fun x => DFunLike.congr_fun
    (RealPart.dual_eigen (step_real b Δ z) hl) x⟩
  rw [delta,RealPart.extend_I]
  exact Complex.ofReal_ne_zero.mpr
    (dual_atom_pos (access hb Δ z) (lambda_pos _ _ _) hn hp hl).ne'

def normalized (b Δ z : ℝ) : H →L[ℂ] H :=
  (lambda b Δ z : ℂ)⁻¹ • oneStep b Δ z

theorem converge (h : PerronData b Δ z u ψ) (f : StrongDual ℂ H) (x : H) :
    Tendsto (fun n : ℕ => f ((normalized b Δ z ^ n) x)) atTop (𝓝 (ψ x * f u)) := by
  let F : Transfer H := ⟨normalized b Δ z, ψ.smulRight u, leftEnd b z, rightEnd⟩
  let : Nontrivial H := ⟨⟨rightEnd,0,rightEnd_ne⟩⟩
  obtain ⟨hP⟩ := perron_normalized h
  have hf : Family (fun _ : Unit => F) :=
    ⟨continuous_const,continuous_const,continuous_const,continuous_const,fun _ => hP.gap⟩
  obtain ⟨_,_,_,_,ha⟩ := hf.approximation
  have hc : Continuous (fun A : H →L[ℂ] H => A x) := continuous_id.clm_apply continuous_const
  have ht : Tendsto (fun n : ℕ => f ((F.T^n) x)) atTop (𝓝 (f (F.P x))) :=
    (f.continuous.comp hc).continuousAt.tendsto.comp (power_limit (ha ()))
  change Tendsto (fun n : ℕ => f ((F.T^n) x)) atTop (𝓝 (f (ψ x • u))) at ht
  rw [map_smul,smul_eq_mul] at ht
  exact ht

theorem delta_ne (h : PerronData b Δ z u ψ) : ψ delta ≠ 0 := by
  obtain ⟨φ,hφ,he⟩ := on_left b Δ z
  have ha := Complex.ofReal_ne_zero.mpr (lambda_pos b Δ z).ne'
  have hpow (n : ℕ) : φ ((normalized b Δ z ^ n) delta) = φ delta := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,normalized,_root_.smul_apply,map_smul,smul_eq_mul,
        he,inv_mul_cancel_left₀ ha]
      exact ih
  have hlim : ψ delta * φ u = φ delta :=
    tendsto_nhds_unique (converge h φ delta) (tendsto_const_nhds.congr' (.of_forall
      fun n => (hpow n).symm))
  exact fun hz => hφ (by rw [← hlim,hz,zero_mul])

theorem lower (b Δ z : ℝ) : ∃ c : ℝ, 0 < c ∧ ∃ m : ℕ, ∀ p q : ℕ, m ≤ p → m ≤ q →
    c * ‖leftEnd b z ((normalized b Δ z ^ (q+p)) rightEnd)‖ ≤
      ‖readBase ((normalized b Δ z ^ q) rightEnd) *
        leftEnd b z ((normalized b Δ z ^ p) delta)‖ := by
  obtain ⟨u,ψ,h⟩ := perron_data b Δ z
  have hl := h.2.2.2.2.1
  have hr := h.2.2.2.2.2
  let A := ‖ψ delta * leftEnd b z u‖
  let B := ‖ψ rightEnd * readBase u‖
  let D := ‖ψ rightEnd * leftEnd b z u‖
  have hA : 0 < A := norm_pos_iff.mpr (mul_ne_zero (delta_ne h) hl)
  have hB : 0 < B := norm_pos_iff.mpr (mul_ne_zero hr (on_right h))
  have hD : 0 < D := norm_pos_iff.mpr (mul_ne_zero hr hl)
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((converge h (leftEnd b z) delta).norm.eventually
    (lt_mem_nhds (half_lt_self hA)))
  obtain ⟨s,hs⟩ := eventually_atTop.1 ((converge h readBase rightEnd).norm.eventually
    (lt_mem_nhds (half_lt_self hB)))
  obtain ⟨d,hd⟩ := eventually_atTop.1 ((converge h (leftEnd b z) rightEnd).norm.eventually
    (gt_mem_nhds (show D < D+1 by linarith)))
  refine ⟨(B/2 * (A/2))/(D+1),by positivity,max (max a s) d,?_⟩
  intro p q hp hq
  rw [norm_mul]
  calc
    _ ≤ B/2 * (A/2) := by
      have hden : ‖leftEnd b z ((normalized b Δ z ^ (q+p)) rightEnd)‖ < D+1 :=
        hd _ (by omega)
      exact (mul_le_mul_of_nonneg_left hden.le (by positivity :
        0 ≤ (B/2 * (A/2))/(D+1))).trans_eq (div_mul_cancel₀ _ (by positivity))
    _ ≤ _ := mul_le_mul (hs q (by omega)).le (ha p (by omega)).le (by positivity) (norm_nonneg _)

#print axioms lower
end XXZ.AnnalsGibbs.Original.Insertion.EmptySite
end
