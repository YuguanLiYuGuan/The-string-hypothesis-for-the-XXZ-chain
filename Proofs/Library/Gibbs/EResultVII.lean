import AnnalsGibbs.EDivVII
import AnnalsGibbs.ESumVII
import AnnalsGibbs.EControlVIISpec

/-! Hamiltonian on exactly the same line as the double-row transfer
matrix. For zero anisotropy use the divided analytic family. -/
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
open Gibbs Gibbs.Bond Product
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical
variable {L : ℕ}
set_option maxHeartbeats 1400000

open Step33.WallCount Filter
open scoped Topology

theorem open_line {η q b : ℂ} {g p Δ : ℝ}
    (hc : sinh η ≠ 0) (hz : cosh η = Δ)
    (hq : q*sinh η = -(2*(g:ℂ))) (hp : b*sinh η = -(2*(p:ℂ)))
    {m : List (Fin L)} (hs : 2 ≤ m.length) (hn : m.Nodup)
    {H : PS L} (hH : IsSelfAdjoint H)
    (he : ∀ i l, m = i::l → inside Δ g i l - fieldZ p L i.val =
      (((L:ℂ)-1)*(Δ:ℂ)) • (1 : PS L) - H)
    {w : EuclideanSpace ℂ (Bits L)} (hw : ‖w‖ = 1)
    (hv : ∀ u : ℂ, ∃ z : ℂ, spinMatrix (Open.tau m η 0 b q u) *ᵥ w.ofLp =
        z • w.ofLp) :
    ∃ e : ℝ, H *ᵥ w.ofLp = (e:ℂ) • w.ofLp := by
  have ev (t : ℂ) : ∃ z : ℂ, traced m η b q t *ᵥ w.ofLp = z • w.ofLp := by
    obtain ⟨z,hz'⟩ := hv (sinh η*t)
    refine ⟨(sinh η)⁻¹ ^ (2*m.length) * z,?_⟩
    rw [traced_eq,smul_mulVec,hz',smul_smul]
  cases m with
  | nil => simp at hs
  | cons i l =>
    specialize he i l rfl
    by_cases hd : Δ = 0
    · subst Δ
      rw [ofReal_zero] at hz
      cases l with
      | nil => simp at hs
      | cons j l =>
        have d := divided_der (r:=p) hc hz hq i j l hn.of_cons
        rw [he,ofReal_zero,mul_zero,zero_smul,zero_sub,smul_neg,← neg_smul] at d
        apply read_energy hH hw (T:=divided i (j::l) η q p) (c:=0) (d:=-2) (by norm_num)
        · simpa only [zero_smul,zero_add] using d
        filter_upwards [(sh_der hc).eventually_ne (c:=(0:ℂ)) one_ne_zero] with t ht
        obtain ⟨v,hv'⟩ := ev t
        rw [divided_eq hc hz hp (List.nodup_cons.mp hn).1,smul_mulVec] at hv'
        have ht' : sh η t ≠ 0 := ht
        refine ⟨(-2*sh η t)⁻¹ * v,?_⟩
        rw [← smul_smul,← hv',inv_smul_smul₀ (by exact mul_ne_zero (by norm_num) ht')]
    · have d := (traced_jet hc hz hq hp i l hn).2
      rw [he] at d
      apply read_energy hH hw (T:=traced (i::l) η b q) (c:=4*(L:ℂ)*Δ^2 - 2)
        (d:=-4*(Δ:ℂ)) (by exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hd)) _
        (Eventually.of_forall ev)
      convert! d using 1
      module

theorem open_energy {a p g : ℝ} (hc : sinh (I * (a:ℂ)) ≠ 0) {L : ℕ} (hL : 2 ≤ L)
    {w : EuclideanSpace ℂ (Bits L)} (hw : ‖w‖ = 1) (hev : OpenEigen a p g L w) :
    ∃ E : ℝ, reduced (Real.cos a) p g 0 false L *ᵥ w.ofLp = (E:ℂ) • w.ofLp := by
  exact open_line hc (by rw [mul_comm I,cosh_mul_I,ofReal_cos])
    (by rw [Open.ratio,div_mul_cancel₀ _ hc]) (by rw [Open.ratio,div_mul_cancel₀ _ hc])
    (by simpa using hL) (List.nodup_finRange L) (reduced_self _ _ _ _ _ _)
    (sum_ascending hL _ g p) hw hev

theorem open_paper {a p g : ℝ} (hc : sinh (I * (a:ℂ)) ≠ 0) {L : ℕ} (hL : 2 ≤ L)
    {w : EuclideanSpace ℂ (Bits L)} (hw : ‖w‖ = 1) (hev : ∀ u : ℂ, ∃ z : ℂ, spinMatrix
      (Open.tau (List.finRange L).reverse (I * (a:ℂ)) 0 (Open.ratio a p) (Open.ratio a g) u) *ᵥ
        w.ofLp = z • w.ofLp) :
    ∃ E : ℝ, reduced (Real.cos a) g p 0 false L *ᵥ w.ofLp = (E:ℂ) • w.ofLp := by
  exact open_line hc (by rw [mul_comm I,cosh_mul_I,ofReal_cos])
    (by rw [Open.ratio,div_mul_cancel₀ _ hc]) (by rw [Open.ratio,div_mul_cancel₀ _ hc])
    (by simpa using hL) (List.nodup_reverse.mpr (List.nodup_finRange L)) (reduced_self _ _ _ _ _ _)
    (sum_descending hL _ g p) hw hev

#print axioms open_line
#print axioms open_energy
#print axioms open_paper

end XXZ.AnnalsGibbs.Q.Generic.ABA.Energy
end
