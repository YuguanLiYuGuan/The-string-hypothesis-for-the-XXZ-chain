import XXZ.PhaseFourSiteNodeRapid

/-! Entrywise estimates, recording powers of one common bound.
The auxiliary exponents are used only on the complex boundary. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Node
open Step33 Step37
variable {n p q l : ℕ} {K : ℝ} {x y : ℂ}

structure Budget (n : ℕ) (K : ℝ) : Prop where
  size : 100 ≤ K
  count : (n:ℝ)+1 ≤ K
  circle : 2*10^(2*(2*n)) ≤ K
  inverse : (100*(n:ℝ)^2)^2 ≤ K
  dimension : (Fintype.card (Word n):ℝ) ≤ K

def Level (K : ℝ) (p : ℕ) (M : FcMat n) : Prop :=
  ∀ i j, ‖M i j‖ ≤ K^p

theorem Budget.one (h : Budget n K) : 1 ≤ K := by linarith [h.size]

namespace Level

variable {U V : FcMat n}
theorem identity (K : ℝ) (n : ℕ) : Level K 0 (1:FcMat n) := by
  intro i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem zero (K : ℝ) (n : ℕ) : Level K 0 (0:FcMat n) := fun _ _ => by simp

theorem mono (h : Level K p U) (hk : Budget n K) (hp : p ≤ q) : Level K q U :=
  fun i j => (h i j).trans (pow_le_pow_right₀ hk.one hp)

theorem sub (h : Level K p U) (g : Level K q V) (hk : Budget n K) :
    Level K (max p q + 1) (U - V) := by
  intro i j
  rw [Matrix.sub_apply,pow_succ]
  have hu := h.mono hk (le_max_left p q) i j
  have hv := g.mono hk (le_max_right p q) i j
  apply (norm_sub_le _ _).trans
  linarith [mul_le_mul_of_nonneg_left (show 2 ≤ K by linarith [hk.size])
    (pow_nonneg (show 0 ≤ K by linarith [hk.size]) (max p q))]

theorem scale (h : Level K p U) (hk : Budget n K) (hx : ‖x‖ ≤ K^q) :
    Level K (p+q) (x • U) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,mul_comm,pow_add]
  exact mul_le_mul (h i j) hx (norm_nonneg _) (pow_nonneg (by linarith [hk.one]) _)

theorem small (h : Level K p U) (hk : Budget n K) (hx : ‖x‖ ≤ K) :
    Level K (p+1) (x • U) := h.scale hk (q:=1) (by rwa [pow_one])

theorem pivot (h : Level K p (x • U)) (hk : Budget n K) (hx : 1 ≤ ‖x‖*K^q) :
    Level K (p+q) U := by
  intro i j
  have hh := h i j
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul] at hh
  rw [pow_add]
  have hp : 0 ≤ K := by linarith [hk.one]
  linarith [mul_le_mul_of_nonneg_right hh (pow_nonneg hp q),
    mul_le_mul_of_nonneg_right hx (norm_nonneg (U i j))]

theorem mul (h : Level K p U) (g : Level K q V) (hk : Budget n K) :
    Level K (p+q+1) (U * V) := by
  intro i j
  rw [Matrix.mul_apply,pow_succ,pow_add]
  have hp : 0 ≤ K := by linarith [hk.one]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k : Word n, K^p*K^q := sum_le_sum fun k _ => by
      rw [norm_mul]; exact mul_le_mul (h i k) (g k j) (norm_nonneg _) (pow_nonneg hp _)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hk.dimension (by positivity)

theorem unit (h : Level K p (x • U)) (hx : ‖x‖=1) : Level K p U := by
  intro i j
  simpa only [Matrix.smul_apply,smul_eq_mul,norm_mul,hx,one_mul] using h i j

end Level

namespace Budget

variable (h : Budget n K)
include h

theorem power {v r : ℂ} (hv : |v.re| ≤ 1) (hr : ‖r‖ ≤ 1) (j : ℕ) (hj : j ≤ n) :
    ‖a v r ^ (2*j)‖ ≤ K := by
  rw [norm_pow]
  have hh := (a_bound hv hr).1
  exact (pow_le_pow_left₀ (norm_nonneg _) (hh.trans (by norm_num : (6:ℝ) ≤ 10)) _).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by omega : 2*j ≤ 2*(2*n))).trans
      (by linarith [h.circle,show 0 ≤ (10:ℝ)^(2*(2*n)) by positivity]))

theorem high {v r : ℂ} (hv : |v.re| ≤ 1) (hr : ‖r‖ ≤ 1) :
    ‖a v r ^ (2*(2*n))‖ ≤ K := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((a_bound hv hr).1.trans
    (by norm_num : (6:ℝ) ≤ 10)) _).trans
      (by linarith [h.circle,show 0 ≤ (10:ℝ)^(2*(2*n)) by positivity])

theorem polynomial {v r : ℂ} (hv : |v.re| ≤ 1) (hr : ‖r‖=1) (U : ℕ → FcMat n)
    (hU : ∀ j ≤ n, Level K p (U j)) : Level K (p+2) (L U v r n) := by
  have ht (j : ℕ) (hj : j ≤ n) (s t : Word n) :
      ‖L U v r j s t‖ ≤ (j+1:ℝ)*K^(p+1) := by
    induction j with
    | zero =>
      simpa only [L,Nat.cast_zero,zero_add,one_mul] using
        (hU 0 hj).mono h (Nat.le_succ p) s t
    | succ j ih =>
      rw [L,Matrix.add_apply]
      apply (norm_add_le _ _).trans
      rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_pow,hr,one_pow,one_mul,Nat.cast_succ]
      have hx := (hU _ hj).small h (h.power hv hr.le _ hj) s t
      linarith [ih (by omega)]
  intro s t
  rw [show p+2=p+1+1 by omega,pow_succ,mul_comm]
  exact (ht n le_rfl s t).trans (mul_le_mul_of_nonneg_right h.count
    (pow_nonneg (by linarith [h.one]) _))

end Budget
end XXZ.Step61.Site.Node
end

noncomputable section
open Complex Matrix Filter Finset Metric
open scoped Topology
namespace XXZ.Step61.Site.Node
open Step33 Step37
variable {n p q l : ℕ} {K : ℝ}

theorem at_origin {F : ℂ → FcMat n} (hd : ∀ i j, Differentiable ℂ (fun r => F r i j))
    (hc : ∀ r : ℂ, ‖r‖ = 1 → Level K p (F r)) : Level K p (F 0) := by
  intro i j
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd i j).diffContOnCl ?_ (subset_closure (mem_ball_self (by norm_num : (0:ℝ)<1)))
  intro z hz
  exact hc _ (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)) i j

theorem descend (hk : Budget n K) (U : ℕ → FcMat n) (F : ℕ → ℂ → FcMat n)
    (base step : ℕ) (hb : Level K base (U n)) (hf : ∀ r : ℂ, ‖r‖=1 → Level K base (F n r))
    (hd : ∀ j i t, Differentiable ℂ (fun r => F j r i t))
    (hp : ∀ j < n, ∀ p, Level K p (F j 0) → Level K (p+4) (U j))
    (hs : ∀ j < n, ∀ p r, ‖r‖=1 → Level K p (F (j+1) r) → Level K p (U (j+1)) →
      Level K (p+step) (F j r)) :
    ∀ j ≤ n, Level K (base+(step+4)*n) (U j) := by
  let e j := base+(n-j)*(step+4)
  have he (j : ℕ) (hj : j ≤ n) :
      Level K (e j) (U j) ∧ ∀ r : ℂ, ‖r‖=1 → Level K (e j) (F j r) := by
    induction hj using Nat.decreasingInduction with
    | self => simpa [e] using And.intro hb hf
    | of_succ j hj ih =>
      have hv := fun r hr => hs j hj _ r hr (ih.2 r hr) ih.1
      have h₀ : e j=e (j+1)+step+4 := by
        unfold e
        rw [show n-j=n-(j+1)+1 by omega,add_mul,one_mul];omega
      rw [h₀]
      exact ⟨hp j hj _ (at_origin (hd j) hv),fun r hr => (hv r hr).mono hk (by omega)⟩
  exact fun j hj => (he j hj).1.mono hk (by
    rw [Nat.mul_comm (step+4)]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)

end XXZ.Step61.Site.Node
end

noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Node
open Step33 Step37
variable {n p q j : ℕ} {K : ℝ} {z r : ℂ} {U V : ℕ → FcMat n}

private theorem half (hz : |z.re| ≤ 1/2) : |(z/2).re| ≤ 1 ∧ |(-(z/2)).re| ≤ 1 ∧
    |(3*z/2).re| ≤ 1 := by
  rw [abs_le] at hz
  simp [abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor! <;> linarith

theorem Budget.factor (hk : Budget n K) (hz : |z.re| ≤ 1) (hr : ‖r‖ = 1)
    {u : ℂ} (hu : |u.re| ≤ 1) :
    ‖a z r*h u r*a z r^(2*(2*n))‖ ≤ K^3 := by
  rw [norm_mul,norm_mul,show K^3=K*K*K by ring]
  have hK : 0 ≤ K := by linarith [hk.size]
  exact mul_le_mul (mul_le_mul ((a_bound hz hr.le).1.trans (by linarith [hk.size]))
      ((a_bound hu hr.le).2.trans (by linarith [hk.size])) (norm_nonneg _) hK)
    (hk.high hz hr.le) (norm_nonneg _) (by positivity)

theorem Budget.Qstep (hk : Budget n K) (hz : |z.re| ≤ 1/2) (hj : j < n)
    (hr : ‖r‖=1) (hf : Level K p (Qop z r U (j+1))) (hU : Level K p (U (j+1))) :
    Level K (p+7) (Qop z r U j) := by
  have hz' : |z.re| ≤ 1 := by linarith
  have h₀ : |(0:ℂ).re| ≤ 1 := by simp
  have ht : Level K 1 (tr n z r) := fun i k => by
    rw [pow_one]
    exact (tr_bound hz' hr.le i k).trans hk.circle
  have hb : ‖b z r‖ ≤ K :=
    (a_bound hz' (r:=r^2/2) (by rw [norm_div,norm_pow,hr];norm_num)).1.trans (by linarith [hk.size])
  obtain ⟨ha,hc,hd⟩ := half hz
  have h₁ := (ht.mul (hU.small hk (hk.power ha hr.le (j+1) hj)) hk).small hk hb
  have h₂ := (hU.small hk (hk.power hc hr.le (j+1) hj)).scale hk (hk.factor hz' hr h₀)
  have h₃ := (hU.small hk (hk.power hd hr.le (j+1) hj)).scale hk (hk.factor h₀ hr hz')
  have he := (hf.sub (((h₁.sub h₂ hk).sub h₃ hk)) hk).mono hk (q:=p+7) (by omega)
  apply Level.unit (x:=r^2) _ (by rw [norm_pow,hr,one_pow])
  convert he using 1
  simp only [Qop,L,Matrix.mul_add,Matrix.mul_smul]
  module

theorem Budget.Tstep (hk : Budget n K) (hz : |z.re| ≤ 1/2) (hj : j < n)
    (hU : ∀ k ≤ n, Level K q (U k)) (hr : ‖r‖=1)
    (hf : Level K p (Top z r U V (j+1))) (hV : Level K p (V (j+1))) :
    Level K (p+(q+7)) (Top z r U V j) := by
  obtain ⟨ha,hc,-⟩ := half hz
  have h₁ := (hV.small hk (hk.power ha hr.le (j+1) hj)).mul (hk.polynomial hc hr U hU) hk
  have h₂ := (hk.polynomial ha hr U hU).mul (hV.small hk (hk.power hc hr.le (j+1) hj)) hk
  have hb : ‖h 0 r‖ ≤ K :=
    (a_bound (by simp : |(0:ℂ).re| ≤ 1) hr.le).2.trans (by linarith [hk.size])
  have he := (hf.sub ((h₁.sub h₂ hk).small hk hb) hk).mono hk (q:=p+(q+7)) (by omega)
  apply Level.unit (x:=r^2) _ (by rw [norm_pow,hr,one_pow])
  convert he using 1
  simp only [Top,L,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]
  module

theorem Budget.Tconstant (hk : Budget n K) (hz : |z.re| ≤ 1/2)
    (hU : ∀ k ≤ n, Level K q (U k)) (hr : ‖r‖=1) :
    Level K (2*q+8) (constant z r U) := by
  obtain ⟨ha,hc,-⟩ := half hz
  have h₁ := (hk.polynomial ha hr U hU).mul (hk.polynomial hc hr U hU) hk
  have h₂ := (Level.identity K n).small hk (hk.high (by simp : |(0:ℂ).re| ≤ 1) hr.le)
  have hb : ‖2*sinh z*a 0 r‖ ≤ K := by
    rw [norm_mul,norm_mul,norm_ofNat]
    have hu := sinh_bound (show |z.re| ≤ 1 by linarith)
    have hv := (a_bound (by simp : |(0:ℂ).re| ≤ 1) hr.le).1
    nlinarith [norm_nonneg (sinh z),norm_nonneg (a 0 r),hk.size]
  exact ((h₂.sub h₁ hk).small hk hb).mono hk (by omega)

end XXZ.Step61.Site.Node
end

noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Node
open Step33 Step37 Step37.FcWronskian Step60.Fusion Orbit Chart
variable {n m d j p : ℕ} {K : ℝ} {z : ℂ} {P : Formula n}

theorem Budget.inverse_phase (h : Budget n K) (hz : |z.re| ≤ 1/2)
    (hj : j < n) : 1 ≤ ‖exp z * (exp z ^ n)^2 * exp z^j‖*K := by
  have he := exp_bound (z:=-z) (by rw [neg_re,abs_neg];linarith)
  have hh : ‖(Complex.exp z * (Complex.exp z ^ n)^2 * Complex.exp z^j)⁻¹‖ ≤ K := by
    rw [mul_inv,mul_inv,←inv_pow,←inv_pow,←inv_pow,←exp_neg,norm_mul,norm_mul,norm_pow,
      norm_pow,norm_pow,←pow_mul,←pow_succ',←pow_add]
    exact (pow_le_pow_left₀ (norm_nonneg _) (he.trans (by norm_num : (3:ℝ) ≤ 10)) _).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by omega : n*2+1+j ≤ 2*(2*n))).trans
        (by linarith [h.circle,show 0 ≤ (10:ℝ)^(2*(2*n)) by positivity]))
  rw [norm_inv,inv_eq_one_div,div_le_iff₀ (norm_pos_iff.mpr (by simp [Complex.exp_ne_zero]))] at hh
  rwa [mul_comm]

theorem Budget.bound (h : Budget n K) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (hz : ‖z-angle d m‖ = radius n) (hr : UnscaledRead P) (he : Eligible P z 0) :
    ∀ j, Level K (500*n^2) (recovered P (z,0) j) := by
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
  have hQ : ∀ j ≤ n, Level K q (first P z j) := by
    apply descend h (first P z) (fun j r => Qop z r (first P z) j) 1 7
    · rw [first_top]
      exact (Level.identity _ _).mono h (by decide)
    · intro r _
      rw [Qop_full hr he]
      exact (Level.zero _ _).mono h (by decide)
    · exact Qop_diff _ _
    · intro j hj p h₀
      rw [Qop_pivot hr he _ hj] at h₀
      apply h₀.pivot h
      have hh := mul_le_mul (h.inverse_phase hv hj)
        (pow_le_pow_left₀ (by norm_num) (hp j hj) 2) (by positivity) (by linarith [h.inverse_phase hv hj])
      rw [one_mul,one_pow] at hh
      rw [norm_mul,norm_neg,norm_pow]
      apply hh.trans
      rw [mul_pow]
      have ht : K^3 ≤ K^4 := pow_le_pow_right₀ hK (by decide)
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left ht (by positivity))
    exact fun _ hj _ _ hr' hf hU => h.Qstep hv hj hr' hf hU
  have hT : ∀ j ≤ n, Level K (2*q+8+(q+7+4)*n) (second P z j) := by
    apply descend h (second P z) (fun j r => Top z r (first P z) (second P z) j) (2*q+8) (q+7)
    · rw [second_top]
      exact (Level.zero _ _).mono h (by omega)
    · intro r hro
      rw [Top_full hr he hro]
      exact h.Tconstant hv hQ hro
    · exact Top_diff _ _ _
    · intro j hj p h₀
      rw [Top_pivot P z _ hj] at h₀
      apply h₀.pivot h
      rw [norm_neg]
      exact (hp _ hj).trans (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hK (show 1 ≤ 4 by decide)) (norm_nonneg _))
    exact fun _ hj _ _ hr' hf hV => h.Tstep hv hj hQ hr' hf hV
  rintro (k|k)
  · have hh := hQ k.val k.isLt.le
    rw [first,sequence,dite_eq_left (show k.val < n from k.isLt)] at hh
    exact hh.mono h (by unfold q;nlinarith)
  have hh := hT k.val k.isLt.le
  rw [second,sequence,dite_eq_left (show k.val < n from k.isLt)] at hh
  exact hh.mono h (by unfold q;nlinarith)

end XXZ.Step61.Site.Node
end




/-! The bound on the complex circle may be as large as exp(O(n³)).
It enters only through the exponent of the auxiliary analytic factor
in the half-disc estimate. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.Node
open Step33 Step37 Step37.FcWronskian Step60.Fusion Orbit Chart
variable {n m d : ℕ} {K : ℝ} {z : ℂ} {P : Formula n}

theorem budget (hn : 0 < n) : Budget n (Real.exp (100*n)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he (j : ℕ) : (2:ℝ)^j ≤ Real.exp (j:ℝ) := by
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le j
  refine ⟨by linarith [Real.add_one_le_exp (100*n:ℝ)],
    by linarith [Real.add_one_le_exp (100*n:ℝ)],?_,?_,?_⟩
  · have h₁ : 10 ≤ Real.exp 4 := by simpa using (show (10:ℝ) ≤ (2:ℝ)^4 by norm_num).trans (he 4)
    refine (mul_le_mul Real.exp_one_gt_two.le (pow_le_pow_left₀ (by norm_num) h₁ _) (by positivity)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith
  · rw [mul_pow,←pow_mul]
    have h₂ : (100:ℝ)^2 ≤ Real.exp 14 := by
      norm_num
      exact (by norm_num : (10000:ℝ) ≤ (2:ℝ)^14).trans (by simpa using he 14)
    have hv : (n:ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
    apply (mul_le_mul h₂ (pow_le_pow_left₀ (by positivity) hv _) (by positivity)
      (Real.exp_pos _).le).trans
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith
  have hd : (Fintype.card (Word n):ℝ) ≤ 2^(2*n) := by
    rw [show Fintype.card (Word n) = (2*n).choose n from sector_card _ _]
    exact_mod_cast Nat.choose_le_two_pow (2*n) n
  refine (hd.trans (he _)).trans (Real.exp_le_exp.mpr ?_)
  push_cast
  linarith

theorem loss (hn : 0 < n) : 1 ≤ Real.exp (100*n) * radius n^2 ∧
    Real.exp (100*n)^(500*n^2) ≤ Real.exp (210*n+Real.exp (100*n)*radius n^2) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (500000000:ℝ) ≤ Real.exp 30 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 30
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h₂ : (n:ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n:ℝ)]
  have h₃ : 50000*(n:ℝ)^3 ≤ Real.exp (100*n)*radius n^2 := by
    rw [radius,div_pow,one_pow,mul_one_div,le_div_iff₀ (by positivity)]
    calc
      _ = 500000000*(n:ℝ)^7 := by ring
      _ ≤ Real.exp 30 * Real.exp n ^ 7 :=
        mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
        push_cast
        linarith
  refine ⟨le_trans (by linarith [one_le_pow₀ hn' (n:=3)]) h₃,?_⟩
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith

theorem outer (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (hz : ‖z-angle d m‖ = radius n) (hr : UnscaledRead P) (he : Eligible P z 0)
    (j : Index n) (s t : Word n) :
    ‖scaleMatrix n (δ m z) (recovered P (z,0)) j s t‖ ≤
      Real.exp (210*n+Real.exp (100*n)*radius n^2) := by
  have hn' : 0 < n := by omega
  have hv := ((budget hn').bound hm hn hd hz hr he j s t).trans (loss hn').2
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

end XXZ.Step61.Site.Node
end

