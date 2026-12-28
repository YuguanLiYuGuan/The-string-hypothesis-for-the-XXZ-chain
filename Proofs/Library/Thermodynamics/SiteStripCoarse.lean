import XXZ.PhaseFourSiteStripPeriod
import XXZ.PhaseFourSiteNodeValues
import XXZ.PhaseFourSiteLightCoarse

/-! Step 69 §7, an elementary bound before the single-item
asymptotics. The real part is restricted to a compact interval
away from zero. The imaginary parts and the angle are arbitrary. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step61.Site.Fusion
open Step33 Step37
variable {n M : ℕ} {η u v : ℂ} {l L K : ℝ}

theorem broad_trace (hi : η.re=0) (hl : 0<l) (hL : 0≤L)
    (hu : l ≤ |u.re|) (hu' : |u.re| ≤ L)
    (hK : 2 ≤ K) (hs : Real.exp (2*L) ≤ K) (hc : (l/2)⁻¹ ≤ K)
    (M : ℕ) (s t : Word n) :
    ‖transfer n M η u s t‖ ≤
      K^3*((M+1:ℝ)*((2*K^2)^(2*n)*((K^2)^(2+2*n)*((2*K^2)^(2*n)*1)))) := by
  have hk : 0<K := by linarith
  have hn : u.re ≠ 0 := abs_pos.mp (hl.trans_le hu)
  have hw (v : ℂ) (h : |v.re| ≤ 2*L) :=
    And.intro ((both_upper h).1.trans hs) ((both_upper h).2.trans hs)
  have h₀ (j : ℕ) : |(shift η u j).re| ≤ 2*L := by
    simp [shift,hi];linarith
  have h₁ (j : ℕ) : ‖cshift η u j‖⁻¹ ≤ K := by
    apply le_trans _ hc
    apply inv_anti₀ (half_pos hl)
    exact (show l/2 ≤ |(shift η u j).re|/2 by simp [shift,hi];linarith).trans
      (both_lower _).2
  have h₂ : Ratios (cshift η u) M (K^2) := by
    refine ⟨by nlinarith,fun j _ => in_domain hi hn j,?_⟩
    intro i _ j _
    rw [norm_div,div_eq_mul_inv,pow_two]
    exact mul_le_mul (hw _ (h₀ i)).2 (h₁ j) (by positivity) hk.le
  have h₃ : Weights M η (fun _ : Fin (2*n) => u) (K^2) := by
    have hh : K ≤ K^2 := by nlinarith
    exact ⟨sq_nonneg _,fun _ j _ => (hw _ (h₀ j)).1.trans hh,
      fun j _ => (hw _ (by simp [hi,hL])).1.trans hh⟩
  have h₄ := trace_bound (θ:=(0:FcSite n)) h₂ (by simpa using h₃) (by simpa using h₃) s t
  have h₅ : ‖sinh (2*u+M*η)/(2*cosh u*cshift η u M)‖ ≤ K^3 := by
    have hn' : ‖sinh (2*u+M*η)‖ ≤ K := (hw _ (by
      rw [two_mul,add_re,add_re]
      simp only [mul_re,natCast_re,natCast_im,hi,mul_zero,zero_mul,sub_zero,add_zero]
      rw [←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr)).1
    have ht : ‖cosh u‖⁻¹ ≤ K := by simpa [cshift,shift] using h₁ 0
    rw [norm_div,norm_mul,norm_mul,norm_ofNat,div_eq_mul_inv,mul_inv,mul_inv]
    calc
      _ ≤ K*(1*K*K) := by gcongr;norm_num;exact h₁ M
      _ = _ := by ring
  rw [transfer,Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul h₅ h₄ (norm_nonneg _) (by positivity)

end XXZ.Step61.Site.Fusion
end

/-! Use the normalized column to evaluate the bounded matrix.
The loss from the number of physical states is independent of M. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step70.Fusion
open Step33 Step37 Step65.Ray Step61.Site
variable {n : ℕ} {a : ℝ} {l L : ℝ}

theorem probe_bound (M : ℕ) (hl : 0<l) (hL : 0≤L) :
    ∃ C : ℝ, 0<C ∧ ∀ {n : ℕ}, 0<n → ∀ {a : ℝ} (d : Step65.Physical.Data n a)
      (r : Word n) (u : ℂ), l ≤ |u.re| → |u.re| ≤ L →
      ‖probe d r M u‖ ≤ Real.exp (C*n) := by
  let K := (2:ℝ)+Real.exp (2*L)+(l/2)⁻¹
  have hK : 2≤K := by
    unfold K
    linarith [Real.exp_pos (2*L),show 0<(l/2)⁻¹ by positivity]
  have hs : Real.exp (2*L) ≤ K := by
    unfold K
    linarith [show 0<(l/2)⁻¹ by positivity]
  have hc : (l/2)⁻¹ ≤ K := le_add_of_nonneg_left (by positivity)
  let B := Real.log (M+1:ℝ)+23*Real.log K
  have hB : 0≤B := add_nonneg (Real.log_nonneg (by simp))
    (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  refine ⟨8+B,by linarith,?_⟩
  intro n hn a d r u hu hu'
  have ht (s t : Word n) :
      ‖Step61.Site.Fusion.transfer n M (atAngle a) u s t‖ ≤ Real.exp (B*n) :=
    (Step61.Site.Fusion.broad_trace (Step65.Ray.pure a) hl hL hu hu' hK hs hc M s t).trans
      (Step61.Site.Fusion.absorb_trace M hn hK)
  have ho (s : Word n) : ‖column d.H r (atAngle a) s‖ ≤ 1 := by
    rw [column,along,parameter,d.frame.at_center]
    exact Node.entry_bound d.frame.ortho _ _
  let D := Fintype.card (Word n)
  let T := Step61.Site.Fusion.transfer n M (atAngle a) u
  let v := column d.H r (atAngle a)
  have hv (s : Word n) : ‖(T *ᵥ v) s‖ ≤ D*Real.exp (B*n) := by
    rw [Matrix.mulVec,dotProduct]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _t : Word n, Real.exp (B*n) := Finset.sum_le_sum fun t _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (ho t)).trans (ht s t)
      _ = _ := by simp [D]
  change ‖v ⬝ᵥ (T *ᵥ v)‖ ≤ _
  rw [dotProduct]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _s : Word n, D*Real.exp (B*n) := Finset.sum_le_sum fun s _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ho s)).trans (hv s)
    _ = (D:ℝ)^2 * Real.exp (B*n) := by simp [D,pow_two,mul_assoc]
    _ ≤ Real.exp (8*n)*Real.exp (B*n) :=
      mul_le_mul_of_nonneg_right (Step65.Station.dim_exp n) (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add,add_mul 8 B]

end XXZ.Step70.Fusion
end

