import AnnalsGibbs.EZeroVII
import AnnalsGibbs.PVIIIPhysical
import StringsIX.OpEnergyLines
import AnnalsGibbs.ClaudeTBAGapD16

/-!
The relation between 𝐇 and the transfer matrix at u = 0 for the finite chain (02_spectrum.tex:35-53), `Lim.Ends.Hamilton`.

On a common eigenvector of 𝐇 (eigenvalue E) and of the transfer matrices (eigenvalue τ(u)), with [1] = 𝗌(η):
* periodic chains with a twist: E = -[1]τ'(0)/τ(0) + LΔ;
* open chains with fields, Δ ≠ 0: E = -[1]τ'(0)/(2τ(0)) + LΔ - 1/(2Δ);
* open chains, Δ = 0: τ(u) = (-1)^L(2iu - 4u²E) + O(u³).

`Joint z a Δ e φ down w τ E` says that w is such an eigenvector; the scale z of the weights is 0 (rational), I (sine) or
1 (hyperbolic).  Together with `Lim.energy_H_isotropic`, `Lim.energy_H_easyAxis`, `Lim.energy_H_easyPlane` this gives (7.1).
The derivatives of the matrices are those of `AnnalsGibbs.E*VII`.
-/

set_option autoImplicit false

noncomputable section
open Matrix Complex Filter Asymptotics
open scoped Topology Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Ham
open Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy Gibbs Gibbs.Bond
open XXZ.AnnalsGibbs.TBA.Lim
open Step61.Site.Fusion.Spin.Pass (Bits)

variable {L : ℕ}
local notation "PS" => XXZ.AnnalsGibbs.Product.Physical

/-- The coordinate j of A w as a continuous linear function of A. -/
def coordMap (w : Bits L → ℂ) (j : Bits L) : PS L →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A : PS L => (A *ᵥ w) j
      map_add' := fun A B => by rw [add_mulVec]; rfl
      map_smul' := fun c A => by rw [smul_mulVec]; rfl }

/-- The eigenvalue on a fixed vector is differentiable, and the derivative of the matrix has it as eigenvalue. -/
theorem eigen_deriv {T : ℂ → PS L} {D : PS L} (hT : HasDerivAt T D 0) {w : Bits L → ℂ} (hw : w ≠ 0) {τ : ℂ → ℂ}
    (h : ∀ u, T u *ᵥ w = τ u • w) : ∃ τ', HasDerivAt τ τ' 0 ∧ D *ᵥ w = τ' • w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  have hi : w i ≠ 0 := hi
  have h1 : ∀ j, HasDerivAt (fun u => (T u *ᵥ w) j) ((D *ᵥ w) j) 0 := fun j =>
    (coordMap w j).hasFDerivAt.comp_hasDerivAt 0 hT
  have h2 : HasDerivAt τ ((D *ᵥ w) i / w i) 0 := by
    refine ((h1 i).div_const (w i)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    change τ u = (T u *ᵥ w) i / w i
    rw [h u, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
  refine ⟨_, h2, funext fun j => ?_⟩
  have h3 : HasDerivAt (fun u => (T u *ᵥ w) j) ((D *ᵥ w) i / w i * w j) 0 := by
    refine (h2.mul_const (w j)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    change (T u *ᵥ w) j = τ u * w j
    rw [h u]; rfl
  exact (h1 j).unique h3

theorem chain_length (L : ℕ) : (chain L).length = L := by simp [chain]

/-- The transfer matrix of the periodic chain in the variable of `close_jet`, for every scale z of the weights. -/
theorem per_scaled (hL : 2 ≤ L) {z : ℂ} {a Δ : ℝ} (φ : ℝ) (ha : z = 0 → a = 1) (hc : Limit.s z (I*a) ≠ 0)
    (hd : Limit.c z (I*a) = Δ) : ∃ F : ℂ → PS L,
      HasDerivAt F ((((L:ℂ)*Δ) • (1 : PS L) - reduced Δ 0 0 φ true L) * F 0) 0 ∧ (∀ w, F 0 *ᵥ w = 0 → w = 0) ∧
      ∀ u, spinMatrix (Limit.perFull (chain L) z (I*a) (Q.twist φ) u) =
        (Limit.s z (I*a)) ^ L • F ((Limit.s z (I*a))⁻¹ * u) := by
  by_cases hz : z = 0
  · have := ha hz
    subst z a
    have eq : Δ = 1 := by simpa [Limit.c, eq_comm] using hd
    subst Δ
    obtain ⟨d, h⟩ := close_jet hL φ ratMon rat_mon_jet
    refine ⟨fun t => trZ (Q.twist φ) (ratMon (chain L) t), d, h, fun u => ?_⟩
    have e : ∀ t, trZ (Q.twist φ) (ratMon (chain L) t) = I⁻¹ ^ L • spinMatrix
        (Limit.perFull (chain L) 0 I (Q.twist φ) (I*t)) := fun t => by
      rw [trZ, ratMon, chain_length, Limit.perFull, spin_add, spin_smul, smul_add, smul_comm (I⁻¹ ^ L) (Q.twist φ)]
      rfl
    have h1 : Limit.s 0 (I * ((1:ℝ):ℂ)) = I := by rw [Limit.s_zero, ofReal_one, mul_one]; rfl
    change _ = _ • trZ (Q.twist φ) (ratMon (chain L) _)
    rw [h1, e, smul_smul, ← mul_pow, mul_inv_cancel₀ I_ne_zero, one_pow, one_smul, ← mul_assoc,
      mul_inv_cancel₀ I_ne_zero, one_mul, ofReal_one, mul_one]
  have hs : sinh (z*(I*a)) ≠ 0 := by
    rw [Limit.s_ne hz, mul_ne_zero_iff] at hc
    exact hc.2
  obtain ⟨d, h⟩ := periodic_jet hL hs hd φ
  refine ⟨tper L (z*(I*a)) φ, d, h, fun u => ?_⟩
  have e1 : sinh (z*(I*a)) * ((Limit.s z (I*a))⁻¹ * u) = z*u := by
    rw [Limit.s_ne hz, mul_inv, inv_inv, mul_assoc, mul_left_comm, mul_inv_cancel_left₀ hs]
  rw [tper_eq, e1, per_full_scale hz, spin_smul, smul_smul, chain_length, ← mul_pow, Limit.s_ne hz,
    mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- **Periodic chains.**  On a common eigenvector E = -[1]τ'(0)/τ(0) + LΔ and τ(0) ≠ 0, for the three weights
(z = 1, I, 0 stand for sinh, sin and the identity). -/
theorem hamilton_per (hL : 2 ≤ L) {z : ℂ} {a Δ φ : ℝ} (ha : z = 0 → a = 1) (hc : Limit.s z (I*a) ≠ 0)
    (hd : Limit.c z (I*a) = Δ) {w : Bits L → ℂ} (hw : w ≠ 0) {τ : ℂ → ℂ}
    (hτ : ∀ u, spinMatrix (Limit.perFull (chain L) z (I*a) (Q.twist φ) u) *ᵥ w = τ u • w) {E : ℂ}
    (hE : reduced Δ 0 0 φ true L *ᵥ w = E • w) (tw : ℂ) (htw : tw ≠ 0) :
    (Ends.per tw htw).Hamilton (Limit.s z) (I*a) L Δ τ E := by
  obtain ⟨F, d, hF, hu⟩ := per_scaled hL φ ha hc hd
  set g := Limit.s z (I*a) with hg
  have h0 : F 0 *ᵥ w = (g ^ L)⁻¹ • τ 0 • w := by
    have h1 := hτ 0
    rw [hu, mul_zero, smul_mulVec] at h1
    rw [← h1, inv_smul_smul₀ (pow_ne_zero _ hc)]
  have hτ0 : τ 0 ≠ 0 := fun h => hw (hF w (by rw [h0, h, zero_smul, smul_zero]))
  have d1 : HasDerivAt (fun u => g ^ L • F (g⁻¹ * u))
      (g ^ L • (g⁻¹ • ((((L:ℂ)*Δ) • (1 : PS L) - reduced Δ 0 0 φ true L) * F 0))) 0 := by
    have h1 : HasDerivAt (fun u : ℂ => g⁻¹ * u) g⁻¹ 0 := by simpa using (hasDerivAt_id' (0:ℂ)).const_mul g⁻¹
    have h2 : HasDerivAt F ((((L:ℂ)*Δ) • (1 : PS L) - reduced Δ 0 0 φ true L) * F 0) (g⁻¹ * 0) := by rwa [mul_zero]
    exact ((h2.scomp 0 h1).const_smul _).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  obtain ⟨τ', h1, h2⟩ := eigen_deriv d1 hw (τ := τ) fun u => by rw [← hu]; exact hτ u
  have h3 : τ' = g⁻¹ * (τ 0 * (L*Δ - E)) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    have hi : w i ≠ 0 := hi
    rw [smul_mulVec, smul_mulVec, ← mulVec_mulVec, h0, mulVec_smul, mulVec_smul, sub_mulVec, smul_mulVec, one_mulVec, hE] at h2
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h4
    have h5 : g ^ L ≠ 0 := pow_ne_zero _ hc
    apply mul_right_cancel₀ hi
    rw [← h4]; field_simp
  refine ⟨fun _ => ⟨hτ0, h1.differentiableAt, ?_⟩, fun h => h.1.elim⟩
  change E = -(g * logDeriv τ 0) / ((1:ℕ):ℂ) + L * Δ
  rw [logDeriv_apply, h1.deriv, h3]
  field_simp; ring

/-- The sum of the bonds and of the last field along the list m of sites: the interface with `traced_jet`.  For the list
`chain L` (decreasing) H is `reduced Δ gm gp 0 false L`, for `List.finRange L` it is `reduced Δ gp gm 0 false L`. -/
structure Sites (m : List (Fin L)) (Δ gm gp : ℝ) (H : PS L) : Prop where
  len : m.length = L
  nodup : m.Nodup
  sum : ∀ i l, m = i :: l → inside Δ gm i l - fieldZ gp L i.val = (((L:ℂ)-1)*(Δ:ℂ)) • (1 : PS L) - H

theorem sites_down (hL : 2 ≤ L) (Δ gm gp : ℝ) : Sites (chain L) Δ gm gp (reduced Δ gm gp 0 false L) :=
  ⟨chain_length L, List.nodup_reverse.mpr (List.nodup_finRange L), sum_descending hL Δ gm gp⟩

theorem sites_up (hL : 2 ≤ L) (Δ gm gp : ℝ) : Sites (List.finRange L) Δ gm gp (reduced Δ gp gm 0 false L) :=
  ⟨List.length_finRange, List.nodup_finRange L, sum_ascending hL Δ gm gp⟩

/-- The transfer matrix of the open chain in the variable of `traced_jet`, for every scale z of the weights. -/
theorem op_scaled (hL : 2 ≤ L) {z : ℂ} {a Δ gm gp : ℝ} {m : List (Fin L)} {H : PS L} (hm : Sites m Δ gm gp H)
    (ha : z = 0 → a = 1) (hc : Limit.s z (I*a) ≠ 0) (hd : Limit.c z (I*a) = Δ) : ∃ F : ℂ → PS L,
      F 0 = (2*(Δ:ℂ)) • (1 : PS L) ∧ HasDerivAt F ((4*(L:ℂ)*Δ^2-2) • (1 : PS L) + (-(4*(Δ:ℂ))) • H) 0 ∧
      ∀ u, spinMatrix (Limit.opFull m z (I*a) (Limit.ratio z a gp) (Limit.ratio z a gm) u) =
        (Limit.s z (I*a)) ^ (2*L) • F ((Limit.s z (I*a))⁻¹ * u) := by
  obtain ⟨hlen, hn, hsum⟩ := hm
  obtain ⟨i, l, rfl⟩ : ∃ i l, m = i :: l := by
    cases m with
    | nil => simp at hlen; omega
    | cons i l => exact ⟨i, l, rfl⟩
  have hsum := hsum i l rfl
  by_cases hz : z = 0
  · have := ha hz
    subst z a
    have eq : Δ = 1 := by simpa [Limit.c, eq_comm] using hd
    subst Δ
    refine ⟨ratTrace (i::l) (Limit.ratio 0 1 gp) (Limit.ratio 0 1 gm), ?_, ?_, fun u => ?_⟩
    · have h1 := (rat_flow_jet (rat_ratio gm) i l hn).1
      rw [ratTrace, h1, one_apply_eq, one_apply_eq, ofReal_one]
      module
    · have h1 := rat_trace_jet (rat_ratio gm) (rat_ratio gp) i l hn
      rw [hsum] at h1
      convert h1 using 1
      rw [ofReal_one]; module
    · have h1 : Limit.s 0 (I * ((1:ℝ):ℂ)) = I := by rw [Limit.s_zero, ofReal_one, mul_one]; rfl
      rw [h1, rat_trace_eq, hlen, smul_smul, ← mul_pow, mul_inv_cancel₀ I_ne_zero, one_pow, one_smul, ← mul_assoc,
        mul_inv_cancel₀ I_ne_zero, one_mul, ofReal_one, mul_one]
  have hs : sinh (z*(I*a)) ≠ 0 := by
    rw [Limit.s_ne hz, mul_ne_zero_iff] at hc
    exact hc.2
  have b (r : ℝ) : Limit.ratio z a r * z⁻¹ * sinh (z*(I*a)) = -(2*(r:ℂ)) := by
    rw [mul_assoc, ← Limit.s_ne hz, Limit.ratio, div_mul_cancel₀ _ hc]
  obtain ⟨h1, h2⟩ := traced_jet hs hd (b gm) (b gp) i l hn
  rw [hsum] at h2
  refine ⟨_, h1, ?_, fun u => ?_⟩
  · convert h2 using 1
    module
  · have e1 : sinh (z*(I*a)) * ((Limit.s z (I*a))⁻¹ * u) = z*u := by
      rw [Limit.s_ne hz, mul_inv, inv_inv, mul_assoc, mul_left_comm, mul_inv_cancel_left₀ hs]
    rw [traced_eq, e1, op_full_scale hz, spin_smul, smul_smul, hlen, ← mul_pow, Limit.s_ne hz,
      mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- **Open chains, Δ ≠ 0.**  On a common eigenvector E = -[1]τ'(0)/(2τ(0)) + LΔ - 1/(2Δ) and τ(0) ≠ 0. -/
theorem hamilton_op (hL : 2 ≤ L) {z : ℂ} {a Δ gm gp : ℝ} {m : List (Fin L)} {H : PS L} (hm : Sites m Δ gm gp H)
    (ha : z = 0 → a = 1) (hc : Limit.s z (I*a) ≠ 0) (hd : Limit.c z (I*a) = Δ) (hΔ : Δ ≠ 0) {w : Bits L → ℂ} (hw : w ≠ 0)
    {τ : ℂ → ℂ} (hτ : ∀ u, spinMatrix (Limit.opFull m z (I*a) (Limit.ratio z a gp) (Limit.ratio z a gm) u) *ᵥ w = τ u • w)
    {E : ℂ} (hE : H *ᵥ w = E • w) (g₁ g₂ : ℝ) : (Ends.op g₁ g₂).Hamilton (Limit.s z) (I*a) L Δ τ E := by
  obtain ⟨F, hF, d, hu⟩ := op_scaled hL hm ha hc hd
  set g := Limit.s z (I*a) with hg
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  have hi : w i ≠ 0 := hi
  have hΔ' : (Δ:ℂ) ≠ 0 := ofReal_ne_zero.2 hΔ
  have h0 : τ 0 = g ^ (2*L) * (2*Δ) := by
    have h1 := congrFun (hτ 0) i
    rw [hu, mul_zero, hF, smul_mulVec, smul_mulVec, one_mulVec] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    apply mul_right_cancel₀ hi
    rw [← h1]; ring
  have hg2 : g ^ (2*L) ≠ 0 := pow_ne_zero _ hc
  have hτ0 : τ 0 ≠ 0 := by rw [h0]; exact mul_ne_zero hg2 (mul_ne_zero two_ne_zero hΔ')
  have d1 : HasDerivAt (fun u => g ^ (2*L) • F (g⁻¹ * u))
      (g ^ (2*L) • (g⁻¹ • ((4*(L:ℂ)*Δ^2-2) • (1 : PS L) + (-(4*(Δ:ℂ))) • H))) 0 := by
    have h1 : HasDerivAt (fun u : ℂ => g⁻¹ * u) g⁻¹ 0 := by simpa using (hasDerivAt_id' (0:ℂ)).const_mul g⁻¹
    have h2 : HasDerivAt F ((4*(L:ℂ)*Δ^2-2) • (1 : PS L) + (-(4*(Δ:ℂ))) • H) (g⁻¹ * 0) := by
      rwa [mul_zero]
    exact ((h2.scomp 0 h1).const_smul _).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  obtain ⟨τ', h1, h2⟩ := eigen_deriv d1 hw (τ := τ) fun u => by rw [← hu]; exact hτ u
  have h3 : τ' = g ^ (2*L) * (g⁻¹ * (4*L*Δ^2 - 2 - 4*Δ*E)) := by
    rw [smul_mulVec, smul_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hE] at h2
    have h4 := congrFun h2 i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h4
    apply mul_right_cancel₀ hi
    rw [← h4]; ring
  refine ⟨fun _ => ⟨hτ0, h1.differentiableAt, ?_⟩, fun h => (hΔ h.2).elim⟩
  change E = -(g * logDeriv τ 0) / ((2:ℕ):ℂ) + (L * Δ - 1 / (2*Δ))
  rw [logDeriv_apply, h1.deriv, h3, h0]
  field_simp; push_cast; ring

/-- The expansion `zero_expansion` at Δ = 0 for both orders of the sites. -/
theorem free_expansion (hL : 2 ≤ L) {η q b : ℂ} {gm gp : ℝ} {m : List (Fin L)} {H : PS L} (hm : Sites m 0 gm gp H)
    (hc : sinh η = I) (hz : cosh η = 0) (hq : q*sinh η = -(2*(gm:ℂ))) (hp : b*sinh η = -(2*(gp:ℂ))) :
    ∃ R : ℂ → PS L, AnalyticAt ℂ R 0 ∧ ∀ u : ℂ, spinMatrix (Open.tau m η 0 b q u) = (-1:ℂ)^L •
       ((2*I*u) • (1:PS L) - (4*u^2) • H + u^3 • R u) := by
  obtain ⟨hlen, hn, hsum⟩ := hm
  obtain ⟨i, j, l, rfl⟩ : ∃ i j l, m = i :: j :: l := by
    match m, hlen with
    | [], h => simp at h; omega
    | [_], h => simp at h; omega
    | i :: j :: l, _ => exact ⟨i, j, l, rfl⟩
  have hc' : sinh η ≠ 0 := by rw [hc]; exact I_ne_zero
  have he := hsum i (j::l) rfl
  have hd := divided_der (r := gp) hc' hz hq i j l hn.of_cons
  rw [he, ofReal_zero, mul_zero, zero_smul, zero_sub, smul_neg, ← neg_smul] at hd
  have h0 : divided i (j::l) η q gp 0 = 1 := by
    have hg := flow_jet hc' (Δ := 0) (by simpa using hz) hq j l hn.of_cons
    simp [divided, regular, Energy.middle, hg.1, ch, sh, E_diag i]
  obtain ⟨R, hR, e⟩ := quadratic hc' _ (divided_analytic hc' hz i (j::l) q gp) h0 _ hd
  have e' : ∀ t : ℂ, traced (i::j::l) η b q t = (-2*t) • (1:PS L) + (4*t^2) • H + t^3 • R t := fun t =>
    (divided_eq hc' hz hp (List.nodup_cons.mp hn).1 q t).trans (e t)
  let f : ℂ → ℂ := fun u => -I*u
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.mul analyticAt_id
  have hr : AnalyticAt ℂ R (f 0) := by simpa [f] using hR
  refine ⟨fun u => (-I)^3 • R (f u), (analyticAt_const (v := (-I)^3)).smul (hr.comp hf), fun u => ?_⟩
  have h := e' (f u)
  have hh : I⁻¹ ^ (2*L) = (-1:ℂ)^L := by rw [pow_mul, inv_pow, I_sq]; simp
  rw [traced_eq, hc, hlen, hh, show I*f u = u by simp [f, ← mul_assoc]] at h
  apply_fun (fun A : PS L => (-1:ℂ)^L • A) at h
  simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h
  rw [h]
  congr 1
  rw [show -2*f u = 2*I*u by unfold f; ring, show (f u)^2 = -u^2 by simp [f, mul_pow, I_sq],
      show (f u)^3 = u^3 * (-I)^3 by unfold f; ring]
  module

/-- **Open chains, Δ = 0.**  τ(u) = (-1)^L (2iu - 4u²E) + O(u³) on a common eigenvector. -/
theorem hamilton_free (hL : 2 ≤ L) {a gm gp : ℝ} {m : List (Fin L)} {H : PS L} (hm : Sites m 0 gm gp H)
    (ha : sinh (I*(a:ℂ)) = I) (hd : cosh (I*(a:ℂ)) = 0) {w : Bits L → ℂ}
    (hw : w ≠ 0) {τ : ℂ → ℂ}
    (hτ : ∀ u, spinMatrix (Limit.opFull m 1 (I*a) (Limit.ratio 1 a gp) (Limit.ratio 1 a gm) u) *ᵥ w = τ u • w)
    {E : ℂ} (hE : H *ᵥ w = E • w) (g₁ g₂ : ℝ) :
    (Ends.op g₁ g₂).Hamilton sinh (I*a) L 0 τ E := by
  have hs : Limit.s 1 (I*(a:ℂ)) = I := by rw [Limit.s_ne one_ne_zero, one_mul, inv_one, one_mul, ha]
  have b (r : ℝ) : Limit.ratio 1 a r * sinh (I*(a:ℂ)) = -(2*(r:ℂ)) := by
    rw [ha, Limit.ratio, hs, div_mul_cancel₀ _ I_ne_zero]
  obtain ⟨R, hR, h1⟩ := free_expansion hL hm ha hd (b gm) (b gp)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  have hi : w i ≠ 0 := hi
  have h2 : ∀ u, τ u - (-1)^L * (2*I*u - 4*u^2*E) = u^3 * ((-1)^L * ((R u *ᵥ w) i / w i)) := fun u => by
    have h3 := congrFun (hτ u) i
    rw [op_full_scale one_ne_zero] at h3
    simp only [inv_one, one_pow, one_smul, one_mul, mul_one] at h3
    rw [h1, smul_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hE] at h3
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at h3
    field_simp
    linear_combination (-1:ℂ) * h3
  have h4 : ContinuousAt (fun u => (-1:ℂ)^L * ((R u *ᵥ w) i / w i)) 0 :=
    continuousAt_const.mul (((coordMap w i).continuous.continuousAt.comp hR.continuousAt).div_const _)
  refine ⟨fun h => (h ⟨trivial, rfl⟩).elim, fun _ => ?_⟩
  have h5 : (fun u : ℂ => u^3 * ((-1:ℂ)^L * ((R u *ᵥ w) i / w i))) =O[𝓝 0] fun u : ℂ => u^3 * (1:ℂ) :=
    (isBigO_refl _ _).mul (h4.isBigO_one ℂ)
  simp only [mul_one] at h5
  exact h5.congr_left fun u => (h2 u).symm

/-! ### The three weights in the form used by `Lim.energy_H_isotropic`, `energy_H_easyAxis`, `energy_H_easyPlane` -/

/-- w is a common eigenvector of the transfer matrices, with eigenvalue τ(u), and of 𝐇, with eigenvalue E: twist φ at periodic
ends, order `chain L` (true) or `List.finRange L` (false) of the sites and inner and outer fields gm, gp at open ends. -/
def Joint (z : ℂ) (a Δ : ℝ) (e : Ends) (φ : ℝ) (down : Bool) (w : Bits L → ℂ) (τ : ℂ → ℂ) (E : ℂ) : Prop :=
  w ≠ 0 ∧ match e with
  | .per _ _ => (∀ u, spinMatrix (Limit.perFull (chain L) z (I*a) (Q.twist φ) u) *ᵥ w = τ u • w) ∧
      reduced Δ 0 0 φ true L *ᵥ w = E • w
  | .op gm gp => (∀ u, spinMatrix (Limit.opFull (if down then chain L else List.finRange L) z (I*a) (Limit.ratio z a gp)
      (Limit.ratio z a gm) u) *ᵥ w = τ u • w) ∧
    (if down then reduced Δ gm gp 0 false L else reduced Δ gp gm 0 false L) *ᵥ w = E • w

theorem sites_ite (hL : 2 ≤ L) (Δ gm gp : ℝ) (down : Bool) : Sites (if down then chain L else List.finRange L) Δ gm gp
    (if down then reduced Δ gm gp 0 false L else reduced Δ gp gm 0 false L) := by
  cases down
  · exact sites_up hL Δ gm gp
  · exact sites_down hL Δ gm gp

/-- Δ = 1. -/
theorem hamilton_isotropic (hL : 2 ≤ L) {e : Ends} {φ : ℝ} {down : Bool} {w : Bits L → ℂ} {τ : ℂ → ℂ} {E : ℂ}
    (h : Joint 0 1 1 e φ down w τ E) : e.Hamilton id I L 1 τ E := by
  have hc : Limit.s 0 (I * ((1:ℝ):ℂ)) ≠ 0 := by rw [Limit.s_zero, ofReal_one, mul_one]; exact I_ne_zero
  have hd : Limit.c 0 (I * ((1:ℝ):ℂ)) = ((1:ℝ):ℂ) := by simp [Limit.c]
  have h1 : Limit.s 0 = id := Limit.s_zero
  have h2 : I * ((1:ℝ):ℂ) = I := by rw [ofReal_one, mul_one]
  cases e with
  | per tw htw => simpa only [h1, h2] using hamilton_per hL (fun _ => rfl) hc hd h.1 h.2.1 h.2.2 tw htw
  | op gm gp =>
    simpa only [h1, h2] using hamilton_op hL (sites_ite hL 1 gm gp down) (fun _ => rfl) hc hd one_ne_zero h.1 h.2.1 h.2.2 gm gp

/-- Δ > 1. -/
theorem hamilton_easyAxis (hL : 2 ≤ L) {t : ℝ} (ht : 0 < t) {e : Ends} {φ : ℝ} {down : Bool} {w : Bits L → ℂ} {τ : ℂ → ℂ} {E : ℂ}
    (h : Joint I t (Real.cosh t) e φ down w τ E) : e.Hamilton sin (t * I) L (Real.cosh t) τ E := by
  have hc : Limit.s I (I * (t:ℂ)) ≠ 0 := (Limit.trig_denominator _).mpr ht.ne'
  have hd : Limit.c I (I * (t:ℂ)) = Real.cosh t := by
    rw [Limit.c, ← mul_assoc, I_mul_I, neg_one_mul, cosh_neg, ← ofReal_cosh]
  have h1 : Limit.s I = sin := Limit.s_I
  cases e with
  | per tw htw =>
    simpa only [h1, mul_comm I] using hamilton_per hL (fun h => (I_ne_zero h).elim) hc hd h.1 h.2.1 h.2.2 tw htw
  | op gm gp =>
    simpa only [h1, mul_comm I] using
      hamilton_op hL (sites_ite hL _ gm gp down) (fun h => (I_ne_zero h).elim) hc hd (Real.cosh_pos t).ne' h.1 h.2.1 h.2.2 gm gp

/-- Δ = cos πα with 0 < α < 1, including Δ = 0. -/
theorem hamilton_easyPlane (hL : 2 ≤ L) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {e : Ends} {φ : ℝ} {down : Bool} {w : Bits L → ℂ}
    {τ : ℂ → ℂ} {E : ℂ} (h : Joint 1 (Real.pi * α) (Real.cos (Real.pi * α)) e φ down w τ E) :
    e.Hamilton sinh ((Real.pi * α : ℝ) * I) L (Real.cos (Real.pi * α)) τ E := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])
  have h2 : Limit.s 1 = sinh := by funext u; rw [Limit.s_ne one_ne_zero, one_mul, inv_one, one_mul]
  have h3 : sinh (I * ((Real.pi * α : ℝ):ℂ)) = (Real.sin (Real.pi * α) : ℂ) * I := by
    rw [mul_comm I, sinh_mul_I, ← ofReal_sin]
  have hc : Limit.s 1 (I * ((Real.pi * α : ℝ):ℂ)) ≠ 0 := by
    rw [h2, h3]; exact mul_ne_zero (ofReal_ne_zero.mpr hs.ne') I_ne_zero
  have hd : Limit.c 1 (I * ((Real.pi * α : ℝ):ℂ)) = (Real.cos (Real.pi * α) : ℝ) := by
    rw [Limit.c, one_mul, mul_comm I, cosh_mul_I, ← ofReal_cos]
  cases e with
  | per tw htw =>
    simpa only [h2, mul_comm I] using hamilton_per hL (fun h => (one_ne_zero h).elim) hc hd h.1 h.2.1 h.2.2 tw htw
  | op gm gp =>
    by_cases hΔ : Real.cos (Real.pi * α) = 0
    · have h4 : Real.sin (Real.pi * α) = 1 := by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * α)]
      have h5 := h.2.2
      have h6 := sites_ite hL (Real.cos (Real.pi * α)) gm gp down
      rw [hΔ] at h5 h6 ⊢
      rw [mul_comm]
      refine hamilton_free hL h6 (by rw [h3, h4, ofReal_one, one_mul]) ?_ h.1 h.2.1 h5 gm gp
      rw [mul_comm I, cosh_mul_I, ← ofReal_cos, hΔ, ofReal_zero]
    · simpa only [h2, mul_comm I] using
        hamilton_op hL (sites_ite hL _ gm gp down) (fun h => (one_ne_zero h).elim) hc hd hΔ h.1 h.2.1 h.2.2 gm gp

#print axioms hamilton_isotropic
#print axioms hamilton_easyAxis
#print axioms hamilton_easyPlane
end XXZ.AnnalsGibbs.TBA.Bridge.Ham
end
