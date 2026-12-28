import AnnalsGibbs.FactorFamily
import AnnalsGibbs.OpBasisResult
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The open locus used at thermal/02_spectrum.tex:216–224.
We keep the actual creation vectors, the parameters of every root branch
and all their Jacobians in the same witness. Based on Data.basis in
AnnalsGibbs.GenericBasis. Openness is Mathlib's
ContinuousLinearMap.IsInvertible.eventually_nhds, fc4f59e5, Apache-2.0. -/
noncomputable section
open Filter Matrix Complex
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic

variable {X I J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [Fintype J] [Fintype I] {L M : ℕ} {x : X}

omit [CompleteSpace X] in
theorem Regular.nearby_jacobian {F : System X I} (h : Regular F x) :
    ∀ᶠ p in 𝓝 (x,(0 : I → ℂ)),
      (fderiv ℂ F.res p ∘L ContinuousLinearMap.inr ℂ X (I → ℂ)).IsInvertible := by
  have ht : ContinuousAt (fun y => fderiv ℂ F.res y ∘L ContinuousLinearMap.inr ℂ X (I → ℂ))
      (x,(0 : I → ℂ)) := h.analytic_res.fderiv.continuousAt.clm_comp continuousAt_const
  exact ht.tendsto.eventually h.invertible.eventually_nhds

variable {E : X → Equation J} {H : X → ℂ → Matrix (Sector L M) (Sector L M) ℂ}

def Data.full (d : Data E H x) (t : X) : Prop :=
  sinh (d.η t) ≠ 0 ∧ ∃ z : (s : Sector L M) → s.val → ℂ,
    let B (s : Sector L M) := vector s (d.C s (t,z s))
    LinearIndependent ℂ B ∧ ∀ s : Sector L M,
      Allowed (d.F s) (t,z s) ∧
      (fderiv ℂ (d.F s).res (t,z s) ∘L ContinuousLinearMap.inr ℂ X (s.val → ℂ)).IsInvertible ∧
      ∃ (τ : ℂ → ℂ) (q : J → ℂ), (∀ u, H t u *ᵥ B s = τ u • B s) ∧
        q ≠ 0 ∧ ((E t).withEigenvalue τ).TQ ((E t).eval q)

theorem Data.open_full (d : Data E H x) :
    ∃ p, ∀ᶠ t in 𝓝 p, d.full t := by
  classical
  choose z hz ha he using fun s => (d.regular s).branch
  let B := fun (s : Sector L M) (t : X) => d.C s (t,z s t)
  have ht (s) : Tendsto (fun t => (t,z s t)) (𝓝 x) (𝓝 (x,0)) := by
    simpa only [hz s,id_eq] using (continuousAt_id.prodMk (ha s).continuousAt).tendsto
  have hc (s) : ContinuousAt (B s) x := (d.continuous s).comp_of_eq
    (continuousAt_id.prodMk (ha s).continuousAt) (by simp [hz s])
  have hi := vectors_independent B hc (by simpa only [B,hz] using d.lowering)
  have ho := eventually_all.mpr fun s => (ht s).eventually (d.action s)
  have hj := eventually_all.mpr fun s => (ht s).eventually (d.regular s).nearby_jacobian
  have ev : ∀ᶠ t in 𝓝 x, sinh (d.η t) ≠ 0 → d.full t := by
    filter_upwards [hi,ho,hj,eventually_all.mpr he] with t hit hot hjt het hn
    refine ⟨hn,fun s => z s t,hit,fun s => ?_⟩
    have hn' : sinh ((d.F s).η t) ≠ 0 := by rw [d.same]; exact hn
    have h := (het s).2 hn'
    exact ⟨h,hjt s,hot s hn' h (hit.ne_zero s)⟩
  have hv : ∀ᶠ t in 𝓝 x, ContinuousAt (fun z => sinh (d.η z)) t :=
    (analyticAt_sinh.comp d.analytic).eventually_analyticAt.mono fun _ h => h.continuousAt
  obtain ⟨p,hn,hn',hf⟩ := (d.varies.and_eventually (hv.and ev.eventually_nhds)).exists
  exact ⟨p,(hn'.eventually_ne hn).mp hf⟩

namespace ABA
variable {l : List (Fin L)}

theorem full_periodic (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ p, ∀ᶠ t in 𝓝 p, (actualData M hl hall).full t :=
  (actualData M hl hall).open_full

theorem full_open (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ p, ∀ᶠ t in 𝓝 p, (Open.actualData M hl hall).full t :=
  (Open.actualData M hl hall).open_full

end ABA
#print axioms Regular.nearby_jacobian
#print axioms Data.open_full
#print axioms ABA.full_periodic
#print axioms ABA.full_open
end XXZ.AnnalsGibbs.Q.Generic
end
