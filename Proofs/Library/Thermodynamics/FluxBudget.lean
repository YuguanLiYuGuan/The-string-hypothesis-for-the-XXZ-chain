import XXZ.PhaseFourFluxBands

/-! Uniform estimate for a row with at most two deleted factors.
Only the undeleted distances have to admit a polynomial lower bound.
Cutting off does not involve taking logarithms at a vanishing distance. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
open Finset
variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ} {R : ℕ → DetRow} {k : ℕ} {α δ ε d M : ℝ}

theorem log_step {x y ρ : ℝ} (hρ : 0 < ρ) (hy : ρ ≤ y) (hx : 0 < x)
    (hε : 0 ≤ ε) (h : x-y ≤ ε*ρ) :
    log x - log y ≤ ε := by
  have hy' := hρ.trans_le hy
  rw [←log_div hx.ne' hy'.ne',log_le_iff_le_exp (by positivity),div_le_iff₀ hy']
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp ε) hy'.le
  linarith [mul_le_mul_of_nonneg_left hy hε]

theorem log_max_step {x y ρ : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (h : |x-y| ≤ ε*ρ) : |log (max ρ x) - log (max ρ y)| ≤ ε := by
  have hl := abs_le.mp h
  have hp : 0 ≤ ε*ρ := by positivity
  rw [abs_sub_le_iff]
  constructor
  · apply log_step hρ (le_max_left _ _) (hρ.trans_le (le_max_left _ _)) hε
    rw [sub_le_iff_le_add]
    exact max_le (by linarith [le_max_left ρ y]) (by linarith [le_max_right ρ y])
  apply log_step hρ (le_max_left _ _) (hρ.trans_le (le_max_left _ _)) hε
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left ρ x]) (by linarith [le_max_right ρ x])

theorem log_clip_diff {x y ρ : ℝ} (hρ : 0 < ρ) (hx : 0 < x)
    (hε : 0 ≤ ε) (h : |x-y| ≤ ε*ρ) :
    |log x - log (max ρ y)| ≤ logCut ρ x + ε := by
  refine (abs_sub_le _ (log (max ρ x)) _).trans
    (add_le_add ?_ (log_max_step hρ hε h))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx (le_max_right _ _)))]
  rw [logCut,Real.log_div hρ.ne' hx.ne']
  rcases le_total ρ x with h|h
  · rw [max_eq_right h,sub_self]
    exact le_max_right _ _
  rw [max_eq_left h]
  exact le_max_left _ _

theorem log_clip_bound (j : ℕ) {x : ℝ} (hx : x ≤ exp M) :
    |log (max (cutoff j) x)| ≤ j + |M| := by
  have hp := cutoff_pos j
  rw [abs_le]
  constructor
  · have := Real.log_le_log hp (le_max_left (cutoff j) x)
    unfold cutoff
    rw [cutoff,log_exp] at this
    linarith only [this,abs_nonneg M]
  rw [log_le_iff_le_exp (hp.trans_le (le_max_left _ _))]
  exact max_le ((cutoff_le j).trans (one_le_exp_iff.mpr (by positivity)))
    (hx.trans (exp_le_exp.mpr (by linarith [le_abs_self M, Nat.cast_nonneg (α:=ℝ) j])))

theorem distance_error {x y u v : ℂ} (hx : ‖x-u‖ ≤ δ/2) (hy : ‖y-v‖ ≤ δ/2) :
    |‖x-y‖-‖u-v‖| ≤ δ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [show x-y-(u-v)=x-u-(y-v) by ring]
  linarith only [norm_sub_le (x-u) (y-v),hx,hy]


end XXZ.Step70.Volume.Slice
end

/-! Uniformly in the evaluation point and the two omitted neighbours. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
open Finset
variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ} {R : ℕ → DetRow} {k : ℕ} {α δ ε d M : ℝ}

variable {κ : Type*} [Fintype κ] {P : ℕ}

def CutPrice (κ : Type*) [Fintype κ] (N P j : ℕ) (d M ε : ℝ) : Prop :=
  (Fintype.card κ:ℝ) * (8*(2*N/d)/N*√(cutoff j) + P*log N/N) ≤ ε ∧
    2*((j:ℝ)+|M|) ≤ N*ε

theorem prices (κ : Type*) [Fintype κ] (hd : 0 < d) (M : ℝ) (P : ℕ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, CutPrice κ n P j d M ε := by
  have ht : Tendsto (fun j => (Fintype.card κ:ℝ)*(16/d*√(cutoff j))) atTop (𝓝 0) := by
    simpa only [sqrt_zero,mul_zero] using
      ((cutoff_limit.sqrt).const_mul (16/d)).const_mul (Fintype.card κ:ℝ)
  filter_upwards [ht.eventually_lt_const hε] with j hj
  have hu : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n : ℕ => (Fintype.card κ:ℝ)*(16/d*√(cutoff j)+P*(log n/n)))
      atTop (𝓝 ((Fintype.card κ:ℝ)*(16/d*√(cutoff j)))) := by
    simpa only [mul_zero,add_zero,mul_assoc] using
      ((hu.const_mul (P:ℝ)).const_add (16/d*√(cutoff j))).const_mul (Fintype.card κ:ℝ)
  filter_upwards [eventually_ge_atTop 1,hv.eventually_lt_const hj,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*((j:ℝ)+|M|)/ε))]
    with n hn hh ht'
  refine ⟨?_,(div_le_iff₀ hε).mp ht'⟩
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have heq : 8*(2*(n:ℝ)/d)/n = 16/d := by field_simp; ring
  rw [heq,mul_div_assoc]
  exact hh.le

theorem CutPrice.estimate {j : ℕ} (h : CutPrice κ N P j d M ε)
    {I : Finset (Fin q)} {label : Fin q → κ} {x t : Fin q → ℝ}
    {a φ : ℝ} {g : Fin q → ℝ} (hN : 1 ≤ N) (hq : q ≤ N)
    (hd : 0 < d) (hε : 0 ≤ ε) (hs : Spaced I label x (2*N/d))
    (hx : ∀ i ∈ I, 0 ≤ x i) (ha : 0 ≤ a)
    (hsep : ∀ i ∈ I, 1/(N:ℝ)^P ≤ ‖detX (x i) (t i)-detX a φ‖)
    (hI : (Finset.univ \ I).card ≤ 2)
    (hg : ∀ i, g i ≤ exp M)
    (he : ∀ i ∈ I, |‖detX (x i) (t i)-detX a φ‖ - g i| ≤ ε * cutoff j) :
    |∑ i ∈ I, log ‖detX (x i) (t i)-detX a φ‖ -
      ∑ i, log (max (cutoff j) (g i))| ≤ 3 * (N*ε) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  let D (i : Fin q) := ‖detX (x i) (t i)-detX a φ‖
  have h₀ : ∑ i ∈ I, logCut (cutoff j) (D i) ≤ N*ε := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp ((hs.logCut_chain (by positivity) hx ha t φ hN
      (cutoff_pos j) (cutoff_le j) hsep).trans h.1)
  let v (i : Fin q) := log (max (cutoff j) (g i))
  have h₁ : |∑ i ∈ I, log (D i) - ∑ i ∈ I, v i| ≤ 2*(N*ε) := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      log_clip_diff (cutoff_pos j) (lt_of_lt_of_le (by positivity) (hsep i hi))
        hε (he i hi)).trans ?_)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have hq' : (I.card:ℝ) ≤ N := by exact_mod_cast (card_le_univ I).trans (by simpa)
    unfold D at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_right hq' hε]
  have h₂ : |∑ i ∈ univ \ I, v i| ≤ N*ε := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ =>
      log_clip_bound j (hg i))).trans (le_trans ?_ h.2))
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
  change |∑ i ∈ I, log (D i) - ∑ i, v i| ≤ _
  rw [←sum_sdiff (f:=v) (subset_univ I),add_comm,←sub_sub]
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])


end XXZ.Step70.Volume.Slice
end

/-! Compare each omitted factor at a true evaluation and an ideal
evaluation. The displacement costs at most one per retained member,
independently of the length of its string. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
open Finset
variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ} {R : ℕ → DetRow} {k : ℕ} {α δ ε d M : ℝ}

open Step68.Shift

def farCost (r : Fin b → ℂ) (v : ℂ) :=
  ∑ j, normalizedLog v (r j)

theorem actualCost (r : Fin b → ℂ) {v : ℂ} (hv : ∀ j, 0 < ‖v-r j‖) :
    log ‖(monicProduct r).eval v‖ - omittedSum r = farCost r v := by
  simp only [monicProduct, Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_C,
    Polynomial.eval_X,norm_prod]
  rw [log_prod (fun j _ => (hv j).ne'),omittedSum,←sum_sub_distrib,farCost]
  refine sum_congr rfl fun j _ => ?_
  have ht : 0 < rootScale (r j) := zero_lt_one.trans_le (le_max_left _ _)
  exact (Real.log_div (hv j).ne' ht.ne').symm

theorem one_log {z w t : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (h : ‖z-w‖ ≤ ε*(ρ/2)) (hp : ρ ≤ ‖w-t‖) :
    0 < ‖z-t‖ ∧ |normalizedLog z t - normalizedLog w t| ≤ ε := by
  have hr := half_pos hρ
  have hu : |‖z-t‖-‖w-t‖| ≤ ε*(ρ/2) :=
    (abs_norm_sub_norm_le _ _).trans (by rwa [sub_sub_sub_cancel_right])
  have hs : ρ/2 ≤ ‖z-t‖ := by
    rw [abs_le] at hu
    linarith only [hu,hp,mul_le_mul_of_nonneg_right he hr.le]
  have H := hr.trans_le hs
  have H' := hρ.trans_le hp
  refine ⟨H,?_⟩
  have ht : 0 < rootScale t := zero_lt_one.trans_le (le_max_left _ _)
  rw [normalizedLog,normalizedLog,log_div H.ne' ht.ne',log_div H'.ne' ht.ne',
    sub_sub_sub_cancel_right,abs_sub_le_iff]
  exact ⟨log_step hr ((by linarith only [hr] : ρ/2 ≤ ρ).trans hp) H hε (le_abs_self _ |>.trans hu),
    log_step hr hs H' hε ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans hu))⟩

def reliable (N P : ℕ) (r : Fin b → ℂ) (v u : ℂ) : Prop :=
  ‖v-u‖ ≤ (1/(N:ℝ))*((1/(N:ℝ)^P)/2) ∧ ∀ j, 1/(N:ℝ)^P ≤ ‖u-r j‖

theorem reliable.compare {P : ℕ} {r : Fin b → ℂ} {v u : ℂ}
    (h : reliable N P r v u) (hN : 1 ≤ N) (hb : b ≤ N) :
    |(log ‖(monicProduct r).eval v‖ - omittedSum r) - farCost r u| ≤ 1 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hj (j : Fin b) := one_log (by positivity : 0 < 1/(N:ℝ)^P)
    (by positivity : 0 ≤ 1/(N:ℝ)) (div_le_self zero_le_one hn) h.1 (h.2 j)
  rw [actualCost _ (fun j => (hj j).1),farCost,farCost,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_card_nsmul _ _ _
    (fun j _ => (hj j).2)) ?_)
  rw [nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one_div,div_le_one hp]
  exact_mod_cast hb

namespace Layout
variable (r : Layout c k R Z)

def tailRoot (β : ℝ) (i : Fin q) := detX (r.x i) (r.angle β i)
def tailSync (β : ℝ) (i : Fin q) (e : Bool) :=
  detX (r.x i) (if e then r.angle β i+2*(π*β) else r.angle β i-2*(π*β))
def U (β : ℝ) (i : Fin q) := farCost w.r (r.tailRoot β i)
def D (β : ℝ) (i : Fin q) := farCost w.r (r.tailSync β i false)

structure Tails (r : Layout c k R Z) (β : ℝ) (P : ℕ) : Prop where
  bare : ∀ i, ∀ j, 1/(N:ℝ)^P ≤ ‖r.tailRoot β i-w.r j‖
  moved : ∀ i e, reliable N P w.r (z w.η (w.v i) e) (r.tailSync β i e)

theorem equate (β : ℝ) (i t : Fin q) (hr : c.rank t+1=c.rank i) (hu : c.head t=c.head i) :
    r.tailSync β t true = r.tailRoot β i ∧ r.tailSync β i false = r.tailRoot β t := by
  have hh : r.row i = r.row t := by rw [←r.headRow i,←hu,r.headRow]
  have hy : r.x i = r.x t := by rw [←r.headReal i,←hu,r.headReal]
  have hx : r.angle β i = r.angle β t + 2*(π*β) := by
    rw [angle,angle,hh,DetRow.member,DetRow.member,←hr]; push_cast; ring
  simp [tailSync,tailRoot,hx,hy]

end Layout

end XXZ.Step70.Volume.Slice
end

/-! Omitted roots are charged only for their total number. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
open Finset
variable {N q b p a : ℕ} {w : Window N q b p a} {c : w.Chain}
  {Z : ℕ → Finset ℝ} {R : ℕ → DetRow} {k : ℕ} {α δ ε d M : ℝ}

open Step68.Shift

def Budget (x : Fin q → ℝ) (r : Fin b → ℂ) (P N : ℕ) (C : ℝ) : Prop :=
  ∀ θ : Fin q → ℝ, (∀ i j, 1/(N:ℝ)^P ≤ ‖detX (x i) (θ i)-r j‖) →
    ∑ i, |farCost r (detX (x i) (θ i))| ≤ (b:ℝ)*(omittedBound C * N)

theorem budget_of_centers {α l M C d : ℝ} {τ : ℕ → Measure ℝ}
    {n q : ℕ → ℕ} {x : ∀ i, Fin (q i) → ℝ}
    (h : Centers α k l M τ n x) (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C)
    (hρ : ∀ j, (ordinaryRow α j).Bounded C) (κ : Type*) [Fintype κ]
    (hd : 0 < d) (P : ℕ) (hn : Tendsto n atTop atTop) :
    ∀ᶠ i in atTop, ∀ (label : Fin (q i) → κ) (b : ℕ) (r : Fin b → ℂ),
      q i ≤ n i → Spaced univ label (x i) (2*n i/d) →
      (∀ j, ∃ y ψ, 0 ≤ y ∧ detX y ψ = r j) → Budget (x i) r P (n i) C := by
  filter_upwards [h.normalized_bound hα hC hρ κ hd P hn] with i hi label b r hq hs hr θ ht
  unfold farCost
  refine (sum_le_sum fun u _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ (omittedBound C * n i) ?_).trans (by simp)
  intro j _
  obtain ⟨a,ψ,ha,hψ⟩ := hr j
  rw [←hψ]
  apply hi label θ a ψ (by simpa) hs ha
  intros u _
  rw [hψ]
  exact ht u j

namespace Layout
variable {r : Layout c k R Z} {β C : ℝ} {P : ℕ}
theorem Tails.omit (h : r.Tails β P) (hn : 1 ≤ N) {ε : ℝ} (he : 1 ≤ ε) :
    r.Omitted (r.U β) (r.D β) ε := by
  have hb : b ≤ N := by have := w.count; omega
  have hu (i e) : |w.tailLog i e - farCost w.r (r.tailSync β i e)| ≤ ε :=
    ((h.moved i e).compare hn hb).trans he
  refine ⟨fun i _ => hu i false,fun i t hi hh => ?_⟩
  obtain ⟨hx,hy⟩ := r.equate β i t hi (r.head_eq i t hh hi)
  rw [U,U,←hx,←hy]
  exact ⟨hu t true,hu i false⟩

theorem Tails.total (h : r.Tails β P) (hn : 1 ≤ N) (hb : Budget r.x w.r P N C) :
    ∑ i, c.tails (r.U β) (r.D β) i ≤ 5*omittedBound C*N*b + 2*N := by
  have hq : q ≤ N := by have := w.count; omega
  have hB : b ≤ N := by have := w.count; omega
  have h₀ : ∑ i, |r.U β i| ≤ b*(omittedBound C * N) := hb (r.angle β) h.bare
  have h₁ : ∑ i, |r.U β (c.head i)| ≤ b*(omittedBound C * N) := by
    simp only [U,tailRoot,r.headReal]
    refine hb _ fun i j => ?_
    simpa only [tailRoot,r.headReal] using h.bare (c.head i) j
  have h₂ : ∑ i, |r.D β (c.head i)| ≤ b*(omittedBound C * N) := by
    simp only [D,tailSync,ite_false,Bool.false_eq_true,r.headReal]
    refine hb _ fun i j => ?_
    simpa only [tailSync,ite_false,Bool.false_eq_true,r.headReal] using (h.moved (c.head i) false).2 j
  have h₃ (e : Bool) : ∑ i, |w.tailLog i e| ≤ q + b*(omittedBound C * N) := by
    have h₄ : ∑ i, |farCost w.r (r.tailSync β i e)| ≤ b*(omittedBound C * N) :=
      hb (fun i => if e then r.angle β i+2*(π*β) else r.angle β i-2*(π*β))
        (fun i j => (h.moved i e).2 j)
    have h₅ (i : Fin q) :
        |w.tailLog i e| ≤ 1 + |farCost w.r (r.tailSync β i e)| :=
      (show |w.tailLog i e| ≤ |w.tailLog i e - farCost w.r (r.tailSync β i e)| + |farCost w.r (r.tailSync β i e)| by simpa using abs_add_le (w.tailLog i e - farCost w.r (r.tailSync β i e)) (farCost w.r (r.tailSync β i e))).trans
        (add_le_add ((h.moved i e).compare hn hB) le_rfl)
    refine (sum_le_sum (s:=univ) fun i _ => h₅ i).trans ?_
    rw [sum_add_distrib]
    simpa using add_le_add_right h₄ (∑ _ : Fin q, (1:ℝ))
  simp only [Window.Chain.tails,sum_add_distrib]
  have hq' : (q:ℝ) ≤ N := by exact_mod_cast hq
  linarith only [h₀,h₁,h₂,h₃ true,h₃ false,hq']

end Layout

end XXZ.Step70.Volume.Slice
end

