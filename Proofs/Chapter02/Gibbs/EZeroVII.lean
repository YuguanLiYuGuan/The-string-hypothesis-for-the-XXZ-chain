import AnnalsGibbs.ECubicVII
/-! At Δ = 0 the first nonscalar term is quadratic. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000


theorem zero_traced {η q b : ℂ} {g p : ℝ}
    (hc : sinh η ≠ 0) (hz : cosh η = 0)
    (hq : q*sinh η = -(2*(g:ℂ))) (hp : b*sinh η = -(2*(p:ℂ)))
    (hL : 2 ≤ L) :
    ∃ R : ℂ → PS L, AnalyticAt ℂ R 0 ∧ ∀ t : ℂ, traced (chain L) η b q t =
       (-2*t) • (1:PS L) + (4*t^2) • reduced 0 g p 0 false L + t^3 • R t := by
  obtain ⟨i,_,l,hl⟩ := at_front hL
  have hn : (i::l).Nodup := hl ▸ List.nodup_reverse.mpr (List.nodup_finRange L)
  have he := sum_descending hL 0 g p i l hl
  rw [hl]
  cases l with
  | nil =>
    have le : L = 1 := by simpa [chain] using congrArg List.length hl
    omega
  | cons j l =>
    have hd := divided_der (r:=p) hc hz hq i j l hn.of_cons
    rw [he,ofReal_zero,mul_zero,zero_smul,zero_sub,smul_neg,← neg_smul] at hd
    have h0 : divided i (j::l) η q p 0 = 1 := by
      have hg := flow_jet hc (Δ:=0) (by simpa using hz) hq j l hn.of_cons
      simp [divided,regular,middle,hg.1,ch,sh,E_diag i]
    obtain ⟨R,hR,e⟩ := quadratic hc _ (divided_analytic hc hz i (j::l) q p) h0 _ hd
    exact ⟨R,hR,fun t => (divided_eq hc hz hp (List.nodup_cons.mp hn).1 q t).trans (e t)⟩

theorem zero_expansion {η q b : ℂ} {g p : ℝ}
    (hc : sinh η = I) (hz : cosh η = 0)
    (hq : q*sinh η = -(2*(g:ℂ))) (hp : b*sinh η = -(2*(p:ℂ)))
    (hL : 2 ≤ L) :
    ∃ R : ℂ → PS L, AnalyticAt ℂ R 0 ∧ ∀ u : ℂ,
      spinMatrix (Open.tau (chain L) η 0 b q u) = (-1:ℂ)^L •
       ((2*I*u) • (1:PS L) - (4*u^2) • reduced 0 g p 0 false L + u^3 • R u) := by
  obtain ⟨R,hR,e⟩ := zero_traced (by rw [hc];exact I_ne_zero) hz hq hp hL
  let f : ℂ → ℂ := fun u => -I*u
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.mul analyticAt_id
  have hr : AnalyticAt ℂ R (f 0) := by simpa [f] using hR
  refine ⟨fun u => (-I)^3 • R (f u),(analyticAt_const (v:=(-I)^3)).smul (hr.comp hf),?_⟩
  intro u
  have h := e (f u)
  have hh : I⁻¹ ^ (2*L) = (-1:ℂ)^L := by rw [pow_mul,inv_pow,I_sq];simp
  rw [traced_eq,hc,show (chain L).length=L by simp [chain],hh,
    show I*f u=u by simp [f,← mul_assoc]] at h
  apply_fun (fun A : PS L => (-1:ℂ)^L • A) at h
  simp only [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at h
  rw [h]
  congr 1
  rw [show -2*f u = 2*I*u by unfold f;ring,
      show (f u)^2 = -u^2 by simp [f,mul_pow,I_sq],
      show (f u)^3 = u^3 * (-I)^3 by unfold f;ring]
  module

#print axioms zero_traced
#print axioms zero_expansion

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
