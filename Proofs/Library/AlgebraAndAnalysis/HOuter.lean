import XXZ.Paper93BHShift
/-! Appendix A.2 of the frozen 93B manuscript. Ordered complex sites.
The proof adapts the homogeneous calculation of PhaseFourSiteNodeRapid
and PhaseFourSiteNodeBounds in this project. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.H
open Bethe Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Site Step61.Site.Node
open Step61.Site.Fusion Step61.Orbit Step61.Chart
set_option maxHeartbeats 1300000
variable {I : Type} [DecidableEq I] {n : ℕ} {z u r : ℂ} {P : Formula n}

variable {m d p q j : ℕ} {K : ℝ} {U V : ℕ → FcMat n} {θ : FcSite n}

lemma within (hk : Budget n K) (ht : ∀ i, ‖θ i‖ ≤ 1/8) (hz : |z.re| ≤ 1)
    (hr : ‖r‖ = 1) : ‖siteShift θ z r‖ ≤ K :=
  (site_bound ht hz hr).trans (by linarith [hk.circle,show 0 ≤ (10:ℝ)^(2*(2*n)) by positivity])

private theorem half (hz : |z.re| ≤ 1/2) : |(z/2).re| ≤ 1 ∧ |(-(z/2)).re| ≤ 1 ∧
    |(3*z/2).re| ≤ 1 := by
  rw [abs_le] at hz
  simp [abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor! <;> linarith

theorem site_factor (hk : Budget n K) (ht : ∀ i, ‖θ i‖ ≤ 1/8) (hz : |z.re| ≤ 1) (hr : ‖r‖ = 1)
    {u : ℂ} (hu : |u.re| ≤ 1) :
    ‖Node.a z r*h u r*siteShift θ z r‖ ≤ K^3 := by
  rw [norm_mul,norm_mul,show K^3=K*K*K by ring]
  have hK : 0 ≤ K := by linarith [hk.size]
  exact mul_le_mul (mul_le_mul ((a_bound hz hr.le).1.trans (by linarith [hk.size]))
      ((a_bound hu hr.le).2.trans (by linarith [hk.size])) (norm_nonneg _) hK)
    (within hk ht hz hr) (norm_nonneg _) (by positivity)

theorem site_Qstep (hk : Budget n K) (ht : ∀ i, ‖θ i‖ ≤ 1/8) (hz : |z.re| ≤ 1/2) (hj : j < n)
    (hr : ‖r‖=1) (hf : Level K p (QopSite θ z r U (j+1))) (hU : Level K p (U (j+1))) :
    Level K (p+7) (QopSite θ z r U j) := by
  have hz' : |z.re| ≤ 1 := by linarith
  have h₀ : |(0:ℂ).re| ≤ 1 := by simp
  have htr : Level K 1 (transfer θ z r) := fun i k => by
    rw [pow_one]
    exact (transfer_bound ht hz hr.le i k).trans hk.circle
  have hb : ‖b z r‖ ≤ K :=
    (a_bound hz' (r:=r^2/2) (by rw [norm_div,norm_pow,hr];norm_num)).1.trans (by linarith [hk.size])
  obtain ⟨ha,hc,hd⟩ := half hz
  have h₁ := (htr.mul (hU.small hk (hk.power ha hr.le (j+1) hj)) hk).small hk hb
  have h₂ := (hU.small hk (hk.power hc hr.le (j+1) hj)).scale hk (site_factor hk ht hz' hr h₀)
  have h₃ := (hU.small hk (hk.power hd hr.le (j+1) hj)).scale hk (site_factor hk ht h₀ hr hz')
  have he := (hf.sub (((h₁.sub h₂ hk).sub h₃ hk)) hk).mono hk (q:=p+7) (by omega)
  apply Level.unit (x:=r^2) _ (by rw [norm_pow,hr,one_pow])
  convert he using 1
  simp only [QopSite,L,Matrix.mul_add,Matrix.mul_smul]
  module

theorem site_Tconstant (hk : Budget n K) (ht : ∀ i, ‖θ i‖ ≤ 1/8) (hz : |z.re| ≤ 1/2)
    (hU : ∀ k ≤ n, Level K q (U k)) (hr : ‖r‖=1) :
    Level K (2*q+8) (constantSite θ z r U) := by
  obtain ⟨ha,hc,-⟩ := half hz
  have h₁ := (hk.polynomial ha hr U hU).mul (hk.polynomial hc hr U hU) hk
  have h₂ := (Level.identity K n).small hk (within hk ht (by simp : |(0:ℂ).re| ≤ 1) hr)
  have hb : ‖2*sinh z*Node.a 0 r‖ ≤ K := by
    rw [norm_mul,norm_mul,norm_ofNat]
    have hu := sinh_bound (show |z.re| ≤ 1 by linarith)
    have hv := (a_bound (by simp : |(0:ℂ).re| ≤ 1) hr.le).1
    nlinarith [norm_nonneg (sinh z),norm_nonneg (Node.a 0 r),hk.size]
  exact ((h₂.sub h₁ hk).small hk hb).mono hk (by omega)

theorem site_Qcoarse (h : Budget n K) (ht : ∀ i, ‖θ i‖ ≤ 1/8) (hv : |z.re| ≤ 1/2)
    (hp : ∀ j : ℕ, j < n → 1 ≤ ‖2*sinh ((n-j:ℕ)*z)‖*K)
    (hr : UnscaledRead P) (he : Eligible P z θ) (k : Fin n) :
    Level K (1+11*n) (recovered P (z,θ) (.inl k)) := by
  have hK := h.one
  let q := 1+(7+4)*n
  have hQ : ∀ j ≤ n, Level K q (firstSite P θ z j) := by
    apply descend h (firstSite P θ z) (fun j r => QopSite θ z r (firstSite P θ z) j) 1 7
    · rw [first_topSite]
      exact (Level.identity _ _).mono h (by decide)
    · intro r _
      rw [Qop_fullSite hr he]
      exact (Level.zero _ _).mono h (by decide)
    · exact Qop_diffSite (θ:=θ) _ _
    · intro j hj p h₀
      rw [Qop_pivotSite hr he _ hj] at h₀
      apply h₀.pivot h
      have hh := mul_le_mul (h.inverse_phase hv hj)
        (pow_le_pow_left₀ (by norm_num) (hp j hj) 2) (by positivity) (by linarith [h.inverse_phase hv hj])
      rw [one_mul,one_pow] at hh
      rw [norm_mul,norm_neg,norm_pow]
      apply hh.trans
      rw [mul_pow]
      have ht : K^3 ≤ K^4 := pow_le_pow_right₀ hK (by decide)
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ht (by positivity))
    exact fun _ hj _ _ hr' hf hU => site_Qstep h ht hv hj hr' hf hU
  have hh := hQ k.val k.isLt.le
  rw [firstSite,Node.sequence,dite_eq_left (show k.val < n from k.isLt)] at hh
  exact hh

theorem site_bound_all (h : Budget n K) (ht : ∀ i, ‖θ i‖ ≤ 1/8) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (hz : ‖z-angle d m‖ = radius n) (hr : UnscaledRead P) (he : Eligible P z θ) :
    ∀ j, Level K (500*n^2) (recovered P (z,θ) j) := by
  have hn' : 0 < n := by omega
  have hK := h.one
  have hv : |z.re| ≤ 1/2 := by
    have hh := abs_re_le_norm (z-angle d m)
    rw [sub_re,angle_re,sub_zero,hz] at hh
    linarith [radius_small hn']
  have hp (j : ℕ) (hj : j < n) : 1 ≤ ‖2*sinh ((n-j:ℕ)*z)‖*K := by
    have hg := gap hm hn hd hz.le (n-j) (by omega) (by omega)
    rw [norm_mul,norm_ofNat]
    have hu : 100*(n:ℝ)^2 ≤ K := by
      have hh : 1 ≤ 100*(n:ℝ)^2 := by nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn']
      nlinarith [h.inverse]
    rw [hz,radius] at hg
    have hh := (div_le_iff₀ (by positivity : 0 < 100*(n:ℝ)^2)).mp (by
      linarith : 1/(100*(n:ℝ)^2) ≤ 2*‖sinh ((n-j:ℕ)*z)‖)
    exact hh.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  let q := 1+(7+4)*n
  have hQ : ∀ j ≤ n, Level K q (firstSite P θ z j) := by
    apply descend h (firstSite P θ z) (fun j r => QopSite θ z r (firstSite P θ z) j) 1 7
    · rw [first_topSite]
      exact (Level.identity _ _).mono h (by decide)
    · intro r _
      rw [Qop_fullSite hr he]
      exact (Level.zero _ _).mono h (by decide)
    · exact Qop_diffSite (θ:=θ) _ _
    · intro j hj p h₀
      rw [Qop_pivotSite hr he _ hj] at h₀
      apply h₀.pivot h
      have hh := mul_le_mul (h.inverse_phase hv hj)
        (pow_le_pow_left₀ (by norm_num) (hp j hj) 2) (by positivity) (by linarith [h.inverse_phase hv hj])
      rw [one_mul,one_pow] at hh
      rw [norm_mul,norm_neg,norm_pow]
      apply hh.trans
      rw [mul_pow]
      have ht : K^3 ≤ K^4 := pow_le_pow_right₀ hK (by decide)
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ht (by positivity))
    exact fun _ hj _ _ hr' hf hU => site_Qstep h ht hv hj hr' hf hU
  have hT : ∀ j ≤ n, Level K (2*q+8+(q+7+4)*n) (secondSite P θ z j) := by
    apply descend h (secondSite P θ z) (fun j r => Node.Top z r (firstSite P θ z) (secondSite P θ z) j) (2*q+8) (q+7)
    · rw [second_topSite]
      exact (Level.zero _ _).mono h (by omega)
    · intro r hro
      rw [Top_fullSite hr he hro]
      exact site_Tconstant h ht hv hQ hro
    · exact Top_diff _ _ _
    · intro j hj p h₀
      rw [Top_pivotSite P θ z _ hj] at h₀
      apply h₀.pivot h
      rw [norm_neg]
      exact (hp _ hj).trans (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hK (show 1 ≤ 4 by decide)) (norm_nonneg _))
    exact fun _ hj _ _ hr' hf hV => h.Tstep hv hj hQ hr' hf hV
  rintro (k|k)
  · have hh := hQ k.val k.isLt.le
    rw [firstSite,Node.sequence,dite_eq_left (show k.val < n from k.isLt)] at hh
    exact hh.mono h (by unfold q;nlinarith)
  have hh := hT k.val k.isLt.le
  rw [secondSite,Node.sequence,dite_eq_left (show k.val < n from k.isLt)] at hh
  exact hh.mono h (by unfold q;nlinarith)

theorem outer_sites (ht : ∀ i, ‖θ i‖ ≤ 1/8) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (hz : ‖z-angle d m‖ = radius n) (hr : UnscaledRead P) (he : Eligible P z θ)
    (j : Index n) (s t : Word n) :
    ‖scaleMatrix n (δ m z) (recovered P (z,θ)) j s t‖ ≤
      Real.exp (210*n+Real.exp (100*n)*radius n^2) := by
  have hn' : 0 < n := by omega
  have hv := (site_bound_all (budget hn') ht hm hn hd hz hr he j s t).trans (loss hn').2
  have hc : ‖δ m z‖ ≤ 1 := by
    apply (delta hm hn hd h0 h1 hz.le).trans
    rw [hz,radius,mul_one_div,div_le_iff₀ (by positivity)]
    have hd' : (m:ℝ)^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) 2
    linarith [sq_nonneg (n:ℝ)]
  rcases j with j|j
  · rw [scaleMatrix,Sum.elim_inl,one_smul]
    exact hv
  rw [scaleMatrix,Sum.elim_inr,Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hv


end XXZ.Paper93B.H
end
