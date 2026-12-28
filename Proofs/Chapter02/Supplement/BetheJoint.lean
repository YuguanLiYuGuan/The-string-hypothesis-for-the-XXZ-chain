import AFBContinuity
import AFBNear
import ProofAttainPass
import ProofBetheRealSolution

/-! Annals 2ceadfc, 02_spectrum.tex:72–87, 300–330.
Adapt ProofAttainPass and ProofAttainCompact to any limiting shifts.
Use Ready.real_solution directly for shifted polynomials. Keep the
same subsequence of normalized vectors and coefficient lines. -/

noncomputable section
namespace XXZ.Annals55.BetheFrame.Inhomogeneous
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize eigen_limit expectation)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1200000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

private theorem pass {ξ : Fin L → ℂ} {S : ℕ → Sample per M hl hall}
    {a : ℕ → Sector L M → ℂ}
    (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0)
    (hZ : Tendsto (fun n => (S n).z) atTop (𝓝 z))
    (hθ : Tendsto (fun n => (S n).θ) atTop (𝓝 ξ))
    (ht : Tendsto (fun n => (S n).t) atTop (𝓝 t))
    (hb : Tendsto (fun n => (S n).b) atTop (𝓝 b))
    (hd : Tendsto (fun n => (S n).d) atTop (𝓝 d))
    (hv : ∀ i, Tendsto (fun n => (S n).B i) atTop (𝓝 (V i)))
    (hq : ∀ i, Tendsto (fun n => a n i • (S n).c i) atTop (𝓝 (q i)))
    (hn : ∀ i, q i ≠ 0)
    (hc : ∀ n i j, conj (a n i * (S n).c i j) = a n i * (S n).c i j) :
    ∃ w : Values L M, ∀ i,
      (∀ u, transfer per M l z ξ t b d u *ᵥ (V i).ofLp = w i u • (V i).ofLp) ∧
      (equation per M z ξ t b d (w i)).RealSolution (q i) := by
  let w : Values L M := fun i u => expectation (transfer per M l z ξ t b d u) (V i).ofLp
  have hr : Ready per l z ξ t b d V w q := by
    intro i
    have lim (u : ℂ) := eigen_limit (f:=fun n => (S n).w i u)
      (v:=fun n => (S n).B i) (w:=V i)
      (transfer_entry_tendsto per M l hZ hθ ht hb hd he u)
      (fun j => ((show Continuous (fun v : EuclideanSpace ℂ (Sector L M) => v j)
        by fun_prop).tendsto _).comp (hv i))
      (fun n => (S n).B.orthonormal.1 i)
      (fun n => ((S n).reg.ready i).1 u)
    refine ⟨fun u => (lim u).2, hn i, ?_⟩
    exact TQ_limit per M (W:=fun n => (S n).w i) hZ hθ ht hb hd he (hq i)
      (fun u => (lim u).1) (fun n => scaled ((S n).reg.ready i).2.2 _)
  refine ⟨w, fun i => ⟨(hr i).1, hr.real_solution hz i (fun j => ?_)⟩⟩
  have hj := tendsto_pi_nhds.mp (hq i) j
  exact tendsto_nhds_unique_of_eventuallyEq ((continuous_conj.tendsto _).comp hj)
    hj (Eventually.of_forall fun n => hc n i j)

/-- A common orthonormal basis and real representatives of the nonzero
polynomials, approximated simultaneously by regular Bethe data. -/
def JointBasis (per : Bool) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (z : ℂ) (ξ : Fin L → ℝ) (t b d : ℝ) (V : Frame L M) (w : Values L M) (q : Coeff L M) : Prop :=
  (∀ i, (∀ u, transfer per M l z (shifts ξ) t b d u *ᵥ (V i).ofLp = w i u • (V i).ofLp) ∧
    (equation per M z (shifts ξ) t b d (w i)).RealSolution (q i)) ∧
  (∀ i, ‖q i‖ = 1) ∧
  ∃ (S : ℕ → Sample per M hl hall) (a : ℕ → Sector L M → ℂ),
    (∀ n, OnScale z (S n).z) ∧ (∀ n i, a n i ≠ 0) ∧
    Tendsto (fun n => ((S n).z,(S n).θ,(S n).t,(S n).b,(S n).d,
      (fun i => (S n).B i),fun i => a n i • (S n).c i))
      atTop (𝓝 (z,shifts ξ,t,b,d,(fun i => V i),q))

/-- Arbitrary real inhomogeneities, including repeated and zero shifts. -/
theorem common_basis (per : Bool) (hM : M ≤ L) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0) (ξ : Fin L → ℝ) (b d : ℝ) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M), JointBasis per hl hall z ξ t b d V w q := by
  obtain ⟨S,hZ,hθ,ht,hb,hd,hs⟩ := samples per ξ hM hl hall hz he b d
  have hr := fun n i => (S n).reg.projective_real hM i
  choose a ha hr' using hr
  let c : ℕ → Coeff L M := fun n i => a n i • (S n).c i
  have hn (n i) : c n i ≠ 0 := smul_ne_zero (ha n i) (((S n).reg.ready i).2.1)
  obtain ⟨σ,V,q,hσ,hv,hq⟩ := RegularLimit.compact (fun n i => (S n).B i)
    c (fun n => (S n).B.orthonormal) hn
  let u (n : ℕ) (i : Sector L M) := (‖c n i‖:ℂ)⁻¹ * a n i
  have hu (n i) : u n i ≠ 0 :=
    mul_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn n i)))) (ha n i)
  have hc (n i j) : conj (u n i * (S n).c i j) = u n i * (S n).c i j := by
    unfold u
    rw [mul_assoc,map_mul,map_inv₀,conj_ofReal,hr']
  have hh (n i) : u n i • (S n).c i = normalize (c n i) := by unfold u; rw [mul_smul]; rfl
  have hne (i) : q i ≠ 0 := norm_ne_zero_iff.mp (by rw [(hq i).2]; exact one_ne_zero)
  have hvq (i) : Tendsto (fun n => u (σ n) i • (S (σ n)).c i) atTop (𝓝 (q i)) := by
    simp_rw [hh]
    exact (hq i).1
  obtain ⟨w,hw⟩ := pass (S:=fun n => S (σ n)) (a:=fun n => u (σ n)) (V:=V)
    hz he (hZ.comp hσ.tendsto_atTop) (hθ.comp hσ.tendsto_atTop) (ht.comp hσ.tendsto_atTop)
    (hb.comp hσ.tendsto_atTop) (hd.comp hσ.tendsto_atTop) hv hvq hne (fun n => hc (σ n))
  refine ⟨V,w,q,hw,fun i => (hq i).2,fun n => S (σ n),fun n => u (σ n),
    fun n => hs (σ n),fun n => hu (σ n),?_⟩
  have h1 : Tendsto (fun n i => (S (σ n)).B i) atTop (𝓝 (fun i => V i)) :=
    tendsto_pi_nhds.mpr hv
  have h2 : Tendsto (fun n i => u (σ n) i • (S (σ n)).c i) atTop (𝓝 q) :=
    tendsto_pi_nhds.mpr hvq
  exact (hZ.comp hσ.tendsto_atTop).prodMk_nhds ((hθ.comp hσ.tendsto_atTop).prodMk_nhds
    ((ht.comp hσ.tendsto_atTop).prodMk_nhds ((hb.comp hσ.tendsto_atTop).prodMk_nhds
      ((hd.comp hσ.tendsto_atTop).prodMk_nhds (h1.prodMk_nhds h2)))))

#print axioms common_basis
end XXZ.Annals55.BetheFrame.Inhomogeneous
end
