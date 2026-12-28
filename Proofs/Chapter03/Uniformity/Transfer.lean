import AFQFamily
import ProofPropagationTrace

/-! Local estimates in the product of real anisotropy and complex (b,z).
Apply the operator branch of ProofPropagationBox, with moving left end. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion.Review
open Filter Gibbs Gibbs.Bond Gibbs.Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 650000

open Propagation

def evT (t : Operator → ℂ) (d : ℝ) (w : Params) := t (pairStep d w)
def evP (P : Operator → Operator) (d : ℝ) (w : Params) := P (pairStep d w)

def data (t : Operator → ℂ) (P : Operator → Operator) (q : Mixed) :=
  Insertion.transfer q.1 (evT t q.1) (evP P q.1) q.2

variable {p : RealParams} {t : Operator → ℂ} {P : Operator → Operator}

theorem estimates (h : Branch p t P) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ q in 𝓝 (toMixed p),
      Estimates (data t P q) C γ ∧ (∀ n, factor (data t P q) n ≠ 0) ∧
      Gap (data t P q) ∧ evT t q.1 q.2 ≠ 0 ∧
      AnalyticAt ℂ (evT t q.1) q.2 ∧ AnalyticAt ℂ (evP P q.1) q.2 := by
  have hs : Continuous (fun q : Mixed => pairStep q.1 q.2) := by
    have hh : Continuous toComplex := by unfold toComplex; fun_prop
    simpa only [Function.comp_def, Propagation.transfer, toComplex] using
      Propagation.continuous_transfer.comp hh
  have hv := ((step_at p).eventually (h.near.and
    (h.root.eventually_analyticAt.and h.projection.eventually_analyticAt))).and (regular h)
  have hz : ∀ᶠ q in 𝓝 (toMixed p), Gap (data t P q) := by
    filter_upwards [hv] with q hq
    have hgap := hq.1.1.2
    exact ⟨hgap.rank,hgap.idempotent,hgap.left,hgap.right,
      (mul_ne_zero_iff.mp hq.2.2.2).2,hgap.spectrum_lt⟩
  have hn (n : ℕ) : factor (data t P (toMixed p)) n ≠ 0 := by
    obtain ⟨a,ha,he⟩ := factor_positive (t:=evT t p.1) (P:=evP P p.1)
      p.2.1 p.1 p.2.2 h.center n
    exact ne_of_eq_of_ne he (Complex.ofReal_ne_zero.mpr ha.ne')
  obtain ⟨C,γ,hC,hg,hf⟩ := around (data t P) (toMixed p) (by
    filter_upwards [hv,hz] with q hq hgap
    have ht : ContinuousAt (fun r : Mixed => t (pairStep r.1 r.2)) q :=
      hq.1.2.1.continuousAt.tendsto.comp (hs.tendsto q)
    exact ⟨(ht.inv₀ hq.1.1.1).smul hs.continuousAt,
      show ContinuousAt (fun r : Mixed => P (pairStep r.1 r.2)) q from
        hq.1.2.2.continuousAt.tendsto.comp (hs.tendsto q),
      (analytic_pairLeft _).continuousAt.comp continuous_snd.continuousAt,
      continuousAt_const,hgap⟩) hn
  refine ⟨C,γ,hC,hg,?_⟩
  filter_upwards [hv,hz,hf] with q hq hgap hw
  exact ⟨hw.1,hw.2,hgap,hq.1.1.1,hq.1.2.1.comp (analytic_pair _ _),
    hq.1.2.2.comp (analytic_pair _ _)⟩

#print axioms estimates
end XXZ.AnnalsGibbs.Original.Insertion.Review
