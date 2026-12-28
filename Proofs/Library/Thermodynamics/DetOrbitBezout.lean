import XXZ.PhaseFourDetOrbitWedge
import XXZ.PhaseThreeChartLift

/-! Step 63 resonance §3 (8). Use the same projection on two rows,
this time both weights are one and the growth scale has exponent 1/2. -/
noncomputable section
open Polynomial Complex Finset
open scoped ComplexConjugate
namespace XXZ.Step65.Orbits.Annulus
variable {r g : Rows 2} {z : ℂ} {A K H δ : ℝ} {a c N : ℕ}

def conjugateRows (r : Rows 2) (i : Fin 2) (z : ℂ) := conj ((r i).eval z)

theorem conjugateRows_smooth (r : Rows 2) (i : Fin 2) :
    ContDiff ℝ 1 (conjugateRows r i) := poly_conj_smooth _

theorem pair_norm (r : Rows 2) (z : ℂ) :
    ‖pairing (conjugateRows r) r z‖ = ∑ i, ‖(r i).eval z‖^2 := by
  have he : pairing (conjugateRows r) r z = ((∑ i, ‖(r i).eval z‖^2 : ℝ) : ℂ) := by
    rw [pairing,ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [conjugateRows,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]

theorem simple_growth {P : ℂ[X]} (h : P.natDegree ≤ N) (z : ℂ) :
    ‖P.eval z‖ ≤ coeffSum P * b 1 z^N := by
  simpa using (growth (s:=1) (d:=0) (m:=N) (P:=P) (by norm_num) (fun _ => by simpa using h) z)

theorem simple_derivative {P : ℂ[X]} (h : P.natDegree ≤ N) (z : ℂ) :
    (1+‖z‖)*‖P.derivative.eval z‖ ≤ 2*N*coeffSum P * b 1 z^N := by
  simpa using (growth_derivative (s:=1) (d:=0) (m:=N) (P:=P) (by norm_num)
    (fun _ => by simpa using h) z)

def pairCost (c : ℕ) (A K : ℝ) := (1+4*c)*A*K

theorem pairEstimate (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hr : ∀ i, (r i).natDegree ≤ c) (hc : ∀ i, coeffSum (r i) ≤ A)
    (hl : ∀ z, (b 1 z^c)^2 ≤ K * ∑ i, ‖(r i).eval z‖^2)
    (hg : ∀ i, (g i).natDegree ≤ N) (hh : ∀ i, coeffSum (g i) ≤ H)
    (hm : ∀ i j, (minor r g i j).natDegree ≤ c+N)
    (hd : ∀ i j, coeffSum (minor r g i j) ≤ δ) (z : ℂ) :
    Estimate (conjugateRows r) r g z (fun _ => 1)
      (b 1 z^c) (b 1 z^N) (pairCost c A K) H δ := by
  have hb := b_pos 1 z
  have h₁ := hl z
  rw [←pair_norm] at h₁
  have hn : pairing (conjugateRows r) r z ≠ 0 := by
    intro he
    rw [he,norm_zero,mul_zero] at h₁
    exact (sq_pos_of_pos (pow_pos hb c)).not_ge h₁
  refine ⟨hn,pow_pos hb _,by unfold pairCost;positivity,fun _ => zero_le_one,?_,?_,?_,?_⟩
  · intro i
    rw [conjugateRows,norm_conj,mul_one]
    have hx := (simple_growth (hr i) z).trans (mul_le_mul_of_nonneg_right (hc i)
      (pow_nonneg hb.le _))
    apply (mul_le_mul_of_nonneg_left hx (pow_nonneg hb.le _)).trans
    have he := mul_le_mul_of_nonneg_left h₁ ha
    have ht : 0 ≤ 4*c*A*K*‖pairing (conjugateRows r) r z‖ := by positivity
    unfold pairCost
    linarith only [he,ht]
  · intro i
    rw [mul_one]
    have hx := (simple_derivative (hr i) z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc i) (by positivity : 0 ≤ 2*(c:ℝ))) (pow_nonneg hb.le _))
    have ht : ‖area (conjugateRows r i) z‖ ≤ 2*‖(derivative (r i)).eval z‖ :=
      poly_conj_area (r i) z
    apply (mul_le_mul_of_nonneg_left ht
      (show 0 ≤ b 1 z^c*(1+‖z‖) by positivity)).trans
    have hx' := mul_le_mul_of_nonneg_left hx (pow_nonneg hb.le c)
    have he := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*(c:ℝ)*A)
    have hy : 0 ≤ A*K*‖pairing (conjugateRows r) r z‖ := by positivity
    unfold pairCost
    linarith only [hx',he,hy]
  · intro i
    rw [one_mul]
    exact (simple_growth (hg i) z).trans (mul_le_mul_of_nonneg_right (hh i) (pow_nonneg hb.le _))
  intro i j
  have hx := (simple_growth (hm i j) z).trans
    (mul_le_mul_of_nonneg_right (hd i j) (pow_nonneg hb.le _))
  rw [minor,eval_sub,eval_mul,eval_mul,pow_add] at hx
  simpa only [one_mul] using hx

end XXZ.Step65.Orbits.Annulus

end

/-! Step 63 resonance §3 (8). Specialize the argument of
PhaseFourDetOrbitApprox to unit weights on either row, retaining
the degree n−deg p and the outer decay exponent 1. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {s a m N : ℕ} {R G : Rows s} {K H δ : ℝ} {W : Fin s → ℂ → ℂ}

theorem unit_plane (hN : N+1 = m+a*1) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hW : ∀ i, ContDiff ℝ 1 (W i))
    (h : ∀ z, Estimate W R G z (fun _ => 1) (b 1 z^m) (b 1 z^N) K H δ) :
    Plane a (1/(1:ℝ)) ((s*K)^2*δ*2^a) (s*K*H*2^a) (scalar W R G) := by
  have hs : 0 < (1:ℕ) := by norm_num
  have hR (z) := (h z).nonzero
  have hK := (h 0).nonneg
  have h₀ (z : ℂ) {T : ℝ} (ht : b 1 z^N ≤ b 1 z^m * T) :
      ‖scalar W R G z‖ ≤ s*K*H*T ∧
      (1+‖z‖)*‖area (scalar W R G) z‖ ≤ (s*K)^2*δ*T := by
    have hb := pow_pos (b_pos 1 z) m
    constructor
    · apply le_of_mul_le_mul_left _ hb
      apply (h z).value.trans
      rw [←mul_assoc]
      apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ s*K*H)).trans
      exact le_of_eq (by ring)
    apply le_of_mul_le_mul_left _ hb
    rw [←mul_assoc]
    apply ((h z).derivative hW hR).trans
    apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (s*K)^2*δ)).trans
    exact le_of_eq (by ring)
  refine ⟨scalar_smooth hW hR _,by positivity,
    (div_le_one (by positivity)).mpr (by norm_num),by positivity,by positivity,?_,?_⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := h₀ z (b_ratio_small hs hN hz)
    exact ⟨h₁,(le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right
      (norm_nonneg _))).trans h₂⟩
  intro z hz
  have hh := b_ratio_large hs hN hz
  rw [mul_assoc] at hh
  obtain ⟨h₁,h₂⟩ := h₀ z hh
  rw [←mul_assoc] at h₁
  rw [←mul_assoc] at h₂
  exact ⟨h₁,(mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (norm_nonneg _)).trans h₂⟩

theorem unit_approx (hN : N+1 = m+a*1) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (hW : ∀ i, ContDiff ℝ 1 (W i))
    (h : ∀ z, Estimate W R G z (fun _ => 1) (b 1 z^m) (b 1 z^N) K H δ) :
    ∃ P : ℂ[X], P.degree < a ∧ ∀ i j, ‖(G i - P*R i).coeff j‖ ≤
      s*K*δ*2^N + (∑ l ∈ (R i).support, ‖(R i).coeff l‖) * ((s*K)^2*δ*2^a/(1/(1:ℝ))) := by
  obtain ⟨P,hP,he⟩ := (unit_plane hN hH hδ hW h).approx
  refine ⟨P,hP,fun i => he (R i) (G i) ?_⟩
  intro z hz
  have hK := (h z).nonneg
  have ht := (h z).residual i
  rw [one_mul] at ht
  apply ht.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b_pos 1 z).le (b_unit (s:=1) (by norm_num) hz) _)
    (by positivity)

def pairLoss (a c N : ℕ) (A K : ℝ) :=
  let C := 2*pairCost c A K
  C*2^N + A*(C^2*2^a)

theorem pair_approx {r g : Rows 2} {A : ℝ}
    (hn : N+1=m+a) (ha : 0 ≤ A) (hk : 0 ≤ K) (hδ : 0 ≤ δ)
    (hr : ∀ i, (r i).natDegree ≤ m) (hc : ∀ i, coeffSum (r i) ≤ A)
    (hl : ∀ z, (b 1 z^m)^2 ≤ K * ∑ i, ‖(r i).eval z‖^2)
    (hg : ∀ i, (g i).natDegree ≤ N)
    (hm : ∀ i j, (minor r g i j).natDegree ≤ m+N)
    (hd : ∀ i j, coeffSum (minor r g i j) ≤ δ) :
    ∃ F : ℂ[X], F.degree < a ∧ ∀ i j,
      ‖(g i-F*r i).coeff j‖ ≤ pairLoss a m N A K * δ := by
  let D := ∑ i, coeffSum (g i)
  have hh : 0 ≤ D := sum_nonneg fun _ _ => coeffSum_nonneg _
  have hs (i) : coeffSum (g i) ≤ D :=
    single_le_sum (f:=fun i => coeffSum (g i)) (fun _ _ => coeffSum_nonneg _) (mem_univ i)
  obtain ⟨F,hF,he⟩ := unit_approx (a:=a) (m:=m) (N:=N) (by omega) hh hδ
    (conjugateRows_smooth r) (pairEstimate ha hk hr hc hl hg hs hm hd)
  refine ⟨F,hF,fun i j => (he i j).trans ?_⟩
  unfold coeffSum at hc
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (hc i) (by positivity))).trans
  unfold pairLoss
  push_cast
  exact le_of_eq (by ring)

end XXZ.Step65.Orbits.Annulus

end

/-! Step 63 resonance §3 (8). Start with any exact algebraic
solution. Subtract a polynomial multiple of the kernel direction.
The degree bound and the coefficient estimates follow together. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {n c : ℕ} {p q G : ℂ[X]} {A K : ℝ}

theorem degree_bound {P : ℂ[X]} (h : P.degree < n) : P.natDegree ≤ n-1 := by
  by_cases hn : P = 0
  · simp [hn]
  have := (natDegree_lt_iff_degree_lt hn).mpr h
  omega

theorem coeffSum_neg (P : ℂ[X]) : coeffSum (-P) = coeffSum P := by
  simp [coeffSum]

theorem minor_two (r g : Rows 2) (he : r 0*g 1-r 1*g 0 = G) (i j : Fin 2) :
    minor r g i j = 0 ∨ minor r g i j = G ∨ minor r g i j = -G := by
  rw [←he]
  unfold minor
  fin_cases i <;> fin_cases j
  · left;ring
  · right;left
    change r 0*g 1-g 0*r 1 = _
    ring
  · right;right
    change r 1*g 0-g 1*r 0 = _
    ring
  left;ring

theorem small_sub {V F : ℂ[X]} (hn : c ≤ n) (hv : V.degree < n)
    (hp : p.natDegree ≤ c) (hf : F.degree < ↑(n-c)) :
    (V-F*p).degree < n := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt hv
  rw [mul_comm]
  simpa only [Nat.add_sub_of_le hn] using Step61.Chart.small_mul hp hf

theorem bezout (hn : 0 < n) (hp : p.Monic) (hc : IsCoprime p q)
    (h₀ : p.natDegree = c) (h₁ : q.natDegree ≤ c) (h₂ : c ≤ n)
    (ha : 0 ≤ A) (hk : 0 ≤ K)
    (hA : coeffSum p ≤ A) (hB : coeffSum q ≤ A)
    (hl : ∀ z, (b 1 z^c)^2 ≤ K * (‖p.eval z‖^2+‖q.eval z‖^2))
    (hg : G.degree < ↑(c+n)) :
    ∃ U V : ℂ[X], U.degree < n ∧ V.degree < n ∧ p*V-q*U = G ∧
      (∀ j, ‖U.coeff j‖ ≤ pairLoss (n-c) c (n-1) A K * coeffSum G) ∧
      (∀ j, ‖V.coeff j‖ ≤ pairLoss (n-c) c (n-1) A K * coeffSum G) := by
  obtain ⟨u,v,hu,hv,he⟩ := Step61.Chart.lift hp hc (H:=G) (b:=n) (e:=n)
    (by omega) (by rwa [h₀]) le_rfl
  rw [degree_eq_natDegree hp.ne_zero,h₀] at hu
  have hu' : u.degree < n := hu.trans_le (WithBot.coe_le_coe.mpr h₂)
  let r : Rows 2 := ![p,q]
  let g : Rows 2 := ![u,v]
  have hr (i : Fin 2) : (r i).natDegree ≤ c := by
    fin_cases i
    · exact h₀.le
    exact h₁
  have hC (i : Fin 2) : coeffSum (r i) ≤ A := by fin_cases i;exact hA;exact hB
  have hd (i : Fin 2) : (g i).natDegree ≤ n-1 := by
    fin_cases i
    · exact degree_bound hu'
    exact degree_bound hv
  have hm (i j : Fin 2) :
      (minor r g i j).natDegree ≤ c+(n-1) ∧ coeffSum (minor r g i j) ≤ coeffSum G := by
    have hD := degree_bound hg
    rcases minor_two r g he i j with h|h|h
    · rw [h,natDegree_zero]
      exact ⟨Nat.zero_le _,by simpa [coeffSum] using coeffSum_nonneg G⟩
    · rw [h]
      exact ⟨by omega,le_rfl⟩
    rw [h,natDegree_neg,coeffSum_neg]
    exact ⟨by omega,le_rfl⟩
  obtain ⟨F,hF,hf⟩ := pair_approx (a:=n-c) (by omega : (n-1)+1=c+(n-c))
    ha hk (coeffSum_nonneg G) hr hC (fun z => by simpa [Fin.sum_univ_two,r] using hl z)
    hd (fun i j => (hm i j).1) (fun i j => (hm i j).2)
  refine ⟨u-F*p,v-F*q,small_sub h₂ hu' h₀.le hF,small_sub h₂ hv h₁ hF,?_,hf 0,hf 1⟩
  linear_combination he

end XXZ.Step65.Orbits.Annulus
