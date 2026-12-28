import AFZPerRow
import AFGPeriodic

/-! Periodic fusion determinants on one coordinate disc. The degree of
the auxiliary representation is l-k-1, and the twist prefactor in the
matrix eigenvalue identity is κ^(-(k+(l-k-1))). We use the actual
homogeneous transfer matrix on the whole spin space. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Metric Inversion.Reorder Inversion.Reorder.Fusion AxPass
open Step61.Site.Fusion.Spin.Pass (Bits)
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {s c : ℂ → ℂ} {E : Set ℝ} {Ω : ℕ → Type*}
  {τ : ∀ n, Ω n → ℂ → ℂ} {t b : ℝ} {k l : ℕ} {a : ℂ}

private theorem cap_trace (Y : EndChart s c E) (k m : ℕ) (η d : ℂ) (b : ℝ)
    (g : ∀ n, Ω n → ℂ → ℂ) (a : ℂ)
    (h : ∀ n, 0 < n → ∀ i, ∃ v : State n, v ≠ 0 ∧ ∀ x : ℝ, x ∉ E →
      op ((Q.twist b ^ (k+m))⁻¹ • traceF s m η b n ((x:ℂ)/2+d)) v =
        g n i (x+a) • v) :
    Cap Y (fun n => n) g a := by
  obtain ⟨C,R,hC,hR,hr⟩ := Y.cap_row m η d
  refine ⟨0,2+(((m:ℝ)+1)+C),R,by positivity,hR,?_⟩
  intro n hn i
  obtain ⟨v,hv,he⟩ := h n hn i
  choose f hf hfg using fun (j : Fin (m+1)) (p q : Bits n) => hr n 1 j j p q
  let D (j : Fin (m+1)) := (Q.twist b ^ (k+m))⁻¹ * Twisted.weight b m j
  have hd (j : Fin (m+1)) : ‖D j‖ = 1 := by
    simp [D,Twisted.weight,norm_pow,Twisted.norm_twist]
  have hcard : (Fintype.card (Fin (m+1)) : ℝ) ≤ Real.exp (((m:ℝ)+1)*n) := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [Fintype.card_fin,Nat.cast_add_one]
    exact le_trans (by linarith [Real.add_one_le_exp ((m:ℝ)+1)] :
      (m:ℝ)+1 ≤ Real.exp ((m:ℝ)+1)) (Real.exp_le_exp.mpr (le_mul_of_one_le_right (by positivity) hn'))
  let T (p q : Bits n) (z : ℂ) := ∑ j, D j * f j p q z
  have ht (p q : Bits n) : DiscBound n (((m:ℝ)+1)+C) R (T p q) := by
    refine DiscBound.sum (f := fun j z => D j * f j p q z) (fun j =>
      ⟨fun z hz => analyticAt_const.mul ((hf j p q).1 z hz), fun z hz => ?_⟩) hcard
    rw [norm_mul, hd, one_mul]
    exact (hf j p q).2 z hz
  obtain ⟨A,hA,ha⟩ := DiscBound.state ht le_rfl hv
  refine ⟨A,hA,fun x hx _ _ => ?_⟩
  simp only [pow_zero,one_mul]
  refine ha _ _ (Y.scale (Y.y x) ^ n •
    ((Q.twist b ^ (k+m))⁻¹ • traceF s m η b n ((x:ℂ)/2+d))) ?_ ?_
  · intro p q
    simp only [T,D,traceF,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hfg j p q x hx]; ring
  · rw [show ∀ (z : ℂ) (M : Product.Physical n), op (z • M) v = z • op M v
          from fun z M => by simp only [op,map_smul,smul_apply], he x hx,smul_smul]

private theorem spectral_shift (t : ℝ) (k : ℕ) (x : ℝ) (a : ℂ) :
    (x:ℂ)/2 + (a/2 + k*(Twisted.grid t).η) = (Twisted.grid t).u ((x+a)/2) k := by
  rw [Inversion.Reorder.Fusion.Ends.u]
  ring

private theorem re_shift (x : ℝ) (ha : a.re = 0) : (((x:ℂ)+a)/2).re = x/2 := by
  simp [ha]

theorem EndChart.cap_per_id (Y : EndChart id (fun _ => 1) {0})
    (h : ∀ n, 0 < n → ∀ i, ∃ v : State n, v ≠ 0 ∧ Twisted.Linear.Eigen b v (τ n i))
    (hkl : k < l) (ha : a.re = 0) :
    Cap Y (fun n => n) (fun n i => Inv.fusedT (.per (Q.twist b) (twist_ne b))
      id (fun _ => 1) 1 n (τ n i) k l) a := by
  let m := l-k-1
  refine cap_trace Y k m Complex.I (a/2 + k*(Twisted.grid 1).η) b _ _ ?_
  intro n hn i
  obtain ⟨v,hv,he⟩ := h n hn i
  refine ⟨v,hv,fun x hx => ?_⟩
  have hne : (((x:ℂ)+a)/2).re ≠ 0 := by rw [re_shift x ha]; exact div_ne_zero hx two_ne_zero
  have H := Twisted.Linear.fused_eigen hne he k m
  rw [Twisted.Linear.fused,spec_per_id,show k+(m+1) = l by omega,show 2*(((x:ℂ)+a)/2) = x+a by ring] at H
  rw [spectral_shift,traceF_rat]
  exact H

theorem EndChart.cap_per_sinh (Y : EndChart Complex.sinh Complex.cosh {0})
    (h : ∀ n, 0 < n → ∀ i, ∃ v : State n, v ≠ 0 ∧ Twisted.Eigen t b v (τ n i))
    (hkl : k < l) (ha : a.re = 0) :
    Cap Y (fun n => n) (fun n i => Inv.fusedT (.per (Q.twist b) (twist_ne b))
      Complex.sinh Complex.cosh t n (τ n i) k l) a := by
  let m := l-k-1
  refine cap_trace Y k m (Twisted.grid t).η (a/2 + k*(Twisted.grid t).η) b _ _ ?_
  intro n hn i
  obtain ⟨v,hv,he⟩ := h n hn i
  refine ⟨v,hv,fun x hx => ?_⟩
  have hne : (((x:ℂ)+a)/2).re ≠ 0 := by rw [re_shift x ha]; exact div_ne_zero hx two_ne_zero
  have H := Twisted.fused_eigen hne he k m
  rw [Twisted.fused,spec_per,show k+(m+1) = l by omega,show 2*(((x:ℂ)+a)/2) = x+a by ring] at H
  rw [spectral_shift,traceF_sinh]
  exact H

theorem EndChart.cap_per_sin (Y : EndChart Complex.sin Complex.cos {x | Real.sin x = 0})
    (h : ∀ n, 0 < n → ∀ i, ∃ v : State n, v ≠ 0 ∧ Twisted.Trig.Eigen t b v (τ n i))
    (hkl : k < l) (ha : a.re = 0) :
    Cap Y (fun n => n) (fun n i => Inv.fusedT (.per (Q.twist b) (twist_ne b))
      Complex.sin Complex.cos t n (τ n i) k l) a := by
  let m := l-k-1
  refine cap_trace Y k m (Twisted.grid t).η (a/2 + k*(Twisted.grid t).η) b _ _ ?_
  intro n hn i
  obtain ⟨v,hv,he⟩ := h n hn i
  refine ⟨v,hv,fun x hx => ?_⟩
  have hne : Real.sin (((x:ℂ)+a)/2).re ≠ 0 := by
    rw [re_shift x ha]
    intro hz
    apply hx
    change Real.sin x = 0
    rw [show x = 2*(x/2) by ring,Real.sin_two_mul,hz,mul_zero,zero_mul]
  have H := Twisted.Trig.fused_eigen hne he k m
  rw [Twisted.Trig.fused,spec_per_sin,show k+(m+1) = l by omega,show 2*(((x:ℂ)+a)/2) = x+a by ring] at H
  rw [spectral_shift,IntegerGrid.trace_sin]
  exact H

#print axioms EndChart.cap_per_id
#print axioms EndChart.cap_per_sinh
#print axioms EndChart.cap_per_sin
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
