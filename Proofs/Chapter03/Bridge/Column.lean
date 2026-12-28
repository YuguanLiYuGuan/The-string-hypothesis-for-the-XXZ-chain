import Bridge.Press
import StringsIX.ZeroIXResult
import AnnalsGibbs.ClaudeTBATayA
import AnnalsGibbs.ClaudeTBAGapA8
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
The column with n temperature pairs at Δ ≥ 1: the data (3.20)-(3.23) and the first line of (3.19).

The StringsIX branch constructs the leading eigenvalues `(thermal hW hw z n).q D y β` of the column on the n pairs of sites
±(η + 𝗌(η)β_i) (`StringsIX.ImpRank`) and proves the Plücker relation (`ImpReflect`), the vacuum values (`ImpCommon`) and the
thermal cumulants (`ZeroIXResult`).  In the variables λ_i = 2𝗌(η)β_i of Section 3.3 they are the function `colT`; the pairs have
dimension two, so the reduced eigenvalues `redT` are 1 for D = 1 and 𝒯_D for D ≥ 2.  Proved here:

* `chainData_isotropic`, `chainData_easyAxis`: every field of `Column.ChainData` for n ≥ 1, the bound uniform in D and, for
  Δ > 1, the period 2π included;
* `mixed_eq`: the mixed derivatives of `Taylor.mixed` and `Jets.mixed` agree;
* `cumulant_leading`: ∂_{[n]} log Λ = ∂_b^n (p + bΔ) at zero for the function `Chain.press`, without hypotheses;
* `LamV_leading`: the function Λ of the two formalizations is the same.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter
open scoped Topology ContDiff Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Distinct.ColumnTrace
open XXZ.Bethe
open XXZ.Step61.Site.Fusion.Spin (slot)

/-! ### Mixed derivatives at zero -/

section Fold
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- The derivative in the directions of a list, the last one first. -/
def dirFold (l : List E) (f : E → ℂ) : E → ℂ := l.foldr (fun v g => Jets.partialAt v g) f

theorem dirFold_analytic (l : List E) {f : E → ℂ} {x : E} (h : AnalyticAt ℂ f x) : AnalyticAt ℂ (dirFold l f) x := by
  induction l with
  | nil => exact h
  | cons v l ih => exact Jets.partial_analytic ih v

theorem partial_congr (v : E) {f g : E → ℂ} {x : E} (h : f =ᶠ[𝓝 x] g) :
    Jets.partialAt v f =ᶠ[𝓝 x] Jets.partialAt v g :=
  (h.fderiv (𝕜 := ℂ)).mono fun _ e => congrArg (fun L : E →L[ℂ] ℂ => L v) e

theorem dirFold_congr (l : List E) {f g : E → ℂ} {x : E} (h : f =ᶠ[𝓝 x] g) : dirFold l f =ᶠ[𝓝 x] dirFold l g := by
  induction l with
  | nil => exact h
  | cons v l ih => exact partial_congr v ih

theorem partial_two (v w : E) {f : E → ℂ} {x : E} (h : AnalyticAt ℂ f x) :
    Jets.partialAt v (Jets.partialAt w f) x = fderiv ℂ (fderiv ℂ f) x v w := by
  have h1 : HasFDerivAt (fun y => fderiv ℂ f y w)
      ((ContinuousLinearMap.apply ℂ ℂ w).comp (fderiv ℂ (fderiv ℂ f) x)) x :=
    (ContinuousLinearMap.apply ℂ ℂ w).hasFDerivAt.comp x h.fderiv.differentiableAt.hasFDerivAt
  change fderiv ℂ (fun y => fderiv ℂ f y w) x v = _
  rw [h1.fderiv]; rfl

theorem partial_swap (v w : E) {f : E → ℂ} {x : E} (h : AnalyticAt ℂ f x) :
    Jets.partialAt v (Jets.partialAt w f) x = Jets.partialAt w (Jets.partialAt v f) x := by
  rw [partial_two v w h, partial_two w v h]
  exact (h.contDiffAt.isSymmSndFDerivAt_of_omega).eq v w

theorem dirFold_perm {l l' : List E} (p : l.Perm l') {f : E → ℂ} {x : E} (h : AnalyticAt ℂ f x) :
    dirFold l f =ᶠ[𝓝 x] dirFold l' f := by
  induction p with
  | nil => rfl
  | cons v _ ih => exact partial_congr v ih
  | swap v w l =>
    filter_upwards [h.eventually_analyticAt] with y hy
    exact partial_swap w v (dirFold_analytic l hy)
  | trans _ _ i1 i2 => exact i1.trans i2

theorem dirFold_comp (A : E' →L[ℂ] E) (l : List E') {g : E → ℂ} {x : E'} (h : AnalyticAt ℂ g (A x)) :
    dirFold l (fun y => g (A y)) =ᶠ[𝓝 x] fun y => dirFold (l.map A) g (A y) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    refine (partial_congr v ih).trans ?_
    filter_upwards [A.continuous.continuousAt.eventually (dirFold_analytic (l.map A) h).eventually_analyticAt] with y hy
    have h1 := hy.differentiableAt.hasFDerivAt.comp y A.hasFDerivAt
    change fderiv ℂ (fun y => dirFold (l.map A) g (A y)) y v = fderiv ℂ (dirFold (l.map A) g) (A y) (A v)
    rw [show fderiv ℂ (fun y => dirFold (l.map A) g (A y)) y = _ from h1.fderiv]; rfl

end Fold

/-- β ↦ (0, β). -/
def consL (n : ℕ) : (Fin n → ℂ) →L[ℂ] (Fin (n+1) → ℂ) :=
  ContinuousLinearMap.pi fun i => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i

theorem consL_apply {n : ℕ} (β : Fin n → ℂ) : consL n β = Fin.cons 0 β := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

theorem consL_dir {n : ℕ} (i : Fin n) : consL n (direction i) = direction i.succ := by
  rw [consL_apply]
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [direction, (Fin.succ_ne_zero i).symm]
  · simp [direction, Pi.single_apply, Fin.succ_inj]

theorem mixed_fold {n : ℕ} : ∀ {F : (Fin n → ℂ) → ℂ}, AnalyticAt ℂ F 0 →
    Taylor.mixed n F = dirFold ((List.finRange n).map direction) F 0 := by
  induction n with
  | zero => intro F _; rfl
  | succ n ih =>
    intro F hF
    have h0 : consL n 0 = 0 := map_zero _
    have h1 : AnalyticAt ℂ (Jets.partialAt (direction (0 : Fin (n+1))) F) (consL n 0) := by
      rw [h0]; exact Jets.partial_analytic hF _
    have h2 : Taylor.d1 F =ᶠ[𝓝 0] fun β => Jets.partialAt (direction (0 : Fin (n+1))) F (consL n β) := by
      have h3 : Tendsto (consL n) (𝓝 0) (𝓝 0) := (consL n).continuous.tendsto' 0 0 h0
      filter_upwards [h3.eventually hF.eventually_analyticAt] with β hβ
      have h4 : HasDerivAt (fun s : ℂ => (Fin.cons s β : Fin (n+1) → ℂ)) (direction 0) 0 := by
        rw [hasDerivAt_pi]
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [direction] using hasDerivAt_id' (0:ℂ)
        · simpa [direction, Pi.single_apply, Fin.succ_ne_zero j] using hasDerivAt_const (0:ℂ) (β j)
      have h5 : HasFDerivAt F (fderiv ℂ F (consL n β)) (Fin.cons (0:ℂ) β) := by
        rw [← consL_apply]; exact hβ.differentiableAt.hasFDerivAt
      exact (h5.comp_hasDerivAt (0:ℂ) h4).deriv
    have h6 : AnalyticAt ℂ (fun β => Jets.partialAt (direction (0 : Fin (n+1))) F (consL n β)) 0 :=
      h1.comp ((consL n).analyticAt 0)
    have h9 : dirFold ((List.finRange n).map direction) (fun β => Jets.partialAt (direction (0 : Fin (n+1))) F (consL n β)) 0 =
        dirFold (((List.finRange n).map direction).map (consL n)) (Jets.partialAt (direction (0 : Fin (n+1))) F) (consL n 0) :=
      (dirFold_comp (consL n) _ h1).self_of_nhds
    change Taylor.mixed n (Taylor.d1 F) = _
    rw [Taylor.mixed_congr h2, ih h6, h9, h0, List.map_map]
    have h7 : (consL n ∘ direction) = fun i : Fin n => direction i.succ := funext consL_dir
    have h8 : dirFold ((List.finRange n).map fun i => direction i.succ) (Jets.partialAt (direction (0 : Fin (n+1))) F) =
        dirFold (((List.finRange n).map fun i => direction i.succ) ++ [direction 0]) F := by
      unfold dirFold; rw [List.foldr_append]; rfl
    rw [h7, h8, (dirFold_perm (List.perm_append_comm) hF).self_of_nhds, List.finRange_succ, List.map_cons, List.map_map]
    rfl

/-- **The mixed derivatives ∂_{[n]} at zero of `Taylor.mixed` and `Jets.mixed` agree** for a function that is analytic there. -/
theorem mixed_eq {n : ℕ} {F : (Fin n → ℂ) → ℂ} (hF : AnalyticAt ℂ F 0) :
    Taylor.mixed n F = Jets.mixed direction Finset.univ F 0 := by
  rw [mixed_fold hF, Jets.mixed, Fin.sort_univ, dirFold, List.foldr_map]

/-- Derivatives of a real function seen as a complex-valued function. -/
theorem iteratedDeriv_ofReal (f : ℝ → ℝ) (n : ℕ) :
    iteratedDeriv n (fun b => (f b : ℂ)) = fun b => ((iteratedDeriv n f b : ℝ) : ℂ) := by
  induction n with
  | zero => funext b; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext b
    by_cases h : DifferentiableAt ℝ (iteratedDeriv n f) b
    · exact h.hasDerivAt.ofReal_comp.deriv
    · rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt, Complex.ofReal_zero]
      intro h1
      have h2 : DifferentiableAt ℝ (fun b => ((iteratedDeriv n f b : ℝ) : ℂ).re) b :=
        (Complex.reCLM.hasFDerivAt.comp b h1.hasFDerivAt).differentiableAt
      exact h h2

/-! ### Bounds and translations of the column operators -/

section Column
variable {ι : Type} [DecidableEq ι]

/-- A bound for the ordered product with a weight g on the auxiliary heights. -/
theorem ordered_bound {f : ℂ → ℂ} {m : ℕ} {η : ℂ} {v : ι → ℂ} {g : ℕ → ℝ} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hg : ∀ l, 0 < g l) {w : SpinAmplitudes ι} (hw : ∀ y, ‖w y‖ ≤ M) (k : ℕ) (a : List ι)
    (h1 : ∀ i ∈ a, ∀ l, l ≤ m → ‖f (v i + l*η)‖ ≤ K/2)
    (h2 : ∀ l, l < m → ‖f ((m-l:ℕ)*η)‖ * g l ≤ K/2 * g (l+1))
    (h3 : ∀ l, 0 < l → l ≤ m → ‖f (l*η)‖ * g l ≤ K/2 * g (l-1)) :
    ∀ l, l ≤ m → ∀ y, ‖ordered f m η v a (slot k w) l y‖ * g l ≤ K^a.length * M * g k := by
  induction a with
  | nil =>
    intro l _ y
    change ‖slot k w l y‖ * g l ≤ _
    unfold slot
    rw [List.length_nil, pow_zero, one_mul]
    split_ifs with h
    · subst h; exact mul_le_mul_of_nonneg_right (hw y) (hg _).le
    · rw [norm_zero, zero_mul]; exact mul_nonneg hM (hg _).le
  | cons i a ih =>
    intro l hl y
    have ih := ih fun j hj => h1 j (List.mem_cons_of_mem _ hj)
    have h1 := h1 i List.mem_cons_self
    change ‖localAction f m η (v i) i (ordered f m η v a (slot k w)) l y‖ * g l ≤ _
    set F := ordered f m η v a (slot k w)
    set B := K^a.length * M * g k
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg (pow_nonneg hK _) hM) (hg k).le
    have hK2 : 0 ≤ K/2 := by linarith
    have d : ∀ r, r ≤ m → ∀ u, ‖f (v i + r*η) * F l u‖ * g l ≤ K/2 * B := fun r hr u => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (h1 r hr) (ih l hl u) (mul_nonneg (norm_nonneg _) (hg l).le) hK2
    have e1 : l < m → ∀ u, ‖f ((m-l:ℕ)*η) * F (l+1) u‖ * g l ≤ K/2 * B := fun h u => by
      calc _ = ‖f ((m-l:ℕ)*η)‖ * g l * ‖F (l+1) u‖ := by rw [norm_mul]; ring
        _ ≤ K/2 * g (l+1) * ‖F (l+1) u‖ := mul_le_mul_of_nonneg_right (h2 l h) (norm_nonneg _)
        _ = K/2 * (‖F (l+1) u‖ * g (l+1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (l+1) h u) hK2
    have e2 : 0 < l → ∀ u, ‖f (l*η) * F (l-1) u‖ * g l ≤ K/2 * B := fun h u => by
      calc _ = ‖f (l*η)‖ * g l * ‖F (l-1) u‖ := by rw [norm_mul]; ring
        _ ≤ K/2 * g (l-1) * ‖F (l-1) u‖ := mul_le_mul_of_nonneg_right (h3 l h hl) (norm_nonneg _)
        _ = K/2 * (‖F (l-1) u‖ * g (l-1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (l-1) (by omega) u) hK2
    have hR : K^(i :: a).length * M * g k = K/2 * B + K/2 * B := by rw [List.length_cons, pow_succ]; ring
    have hKB : 0 ≤ K/2 * B := mul_nonneg hK2 hB
    have add : ∀ p q : ℂ, ‖p‖ * g l ≤ K/2 * B → ‖q‖ * g l ≤ K/2 * B → ‖p + q‖ * g l ≤ K/2 * B + K/2 * B := fun p q hp hq =>
      (mul_le_mul_of_nonneg_right (norm_add_le p q) (hg l).le).trans (by rw [add_mul]; exact add_le_add hp hq)
    rw [hR]
    unfold localAction
    split_ifs with h4 h5 h5
    · exact add _ _ (d l hl y) (e1 h5 _)
    · exact add _ _ (d l hl y) (by rw [norm_zero, zero_mul]; exact hKB)
    · exact add _ _ (d (m-l) (Nat.sub_le m l) y) (e2 h5 _)
    · exact add _ _ (d (m-l) (Nat.sub_le m l) y) (by rw [norm_zero, zero_mul]; exact hKB)

/-- A translation that changes the sign of the weight. -/
theorem ordered_flip {f : ℂ → ℂ} {c : ℂ} (hc : ∀ u, f (u - c) = - f u) (m : ℕ) (η : ℂ) (v : ι → ℂ) (w : SpinAmplitudes ι)
    (k : ℕ) (a : List ι) : ∀ l y, ordered f m η (fun i => v i - c) a (slot k w) l y =
      (-1)^(a.length + l + k) * ordered f m η v a (slot k w) l y := by
  induction a with
  | nil =>
    intro l y
    change slot k w l y = _ * slot k w l y
    unfold slot
    split_ifs with h
    · subst h; rw [List.length_nil, zero_add, ← two_mul, pow_mul]; norm_num
    · simp
  | cons i a ih =>
    intro l y
    change localAction f m η (v i - c) i (ordered f m η (fun i => v i - c) a (slot k w)) l y =
      _ * localAction f m η (v i) i (ordered f m η v a (slot k w)) l y
    have e : ∀ r : ℂ, f (v i - c + r) = - f (v i + r) := fun r => by rw [show v i - c + r = v i + r - c by ring, hc]
    unfold localAction
    simp only [ih, e, List.length_cons]
    split_ifs with h1 h2 h2
    · ring
    · ring
    · obtain ⟨r, rfl⟩ : ∃ r, l = r+1 := ⟨l-1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    · ring

theorem column_flip {W : Q.Weights} {c : ℂ} (hc : ∀ u, W.s (u - c) = - W.s u) (z : ℝ) (ξ : ι → ℂ) (a : List ι) (m : ℕ)
    (y : ℂ) (w : SpinAmplitudes ι) (x : ι → Bool) :
    column W z ξ a m (y + 2*c) w x = (-1)^a.length * column W z ξ a m y w x := by
  have e : shifted W ξ m (y+2*c) = fun i => shifted W ξ m y i - c := by funext i; unfold shifted; ring
  have h : ∀ k ∈ Finset.range (m+1), Complex.exp z ^ k * ordered W.s m W.η (fun i => shifted W ξ m y i - c) a (slot k w) k x =
      (-1)^a.length * (Complex.exp z ^ k * ordered W.s m W.η (shifted W ξ m y) a (slot k w) k x) := fun k _ => by
    rw [ordered_flip hc, add_assoc, pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    ring
  unfold column action
  rw [e, Finset.sum_congr rfl h, ← Finset.mul_sum]
  ring

theorem column_bound {W : Q.Weights} {z : ℝ} {ξ : ι → ℂ} {a : List ι} {m : ℕ} {y : ℂ} {g : ℕ → ℝ} {K M : ℝ} (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hg : ∀ l, 0 < g l) {w : SpinAmplitudes ι} (hw : ∀ y, ‖w y‖ ≤ M)
    (h1 : ∀ i ∈ a, ∀ l, l ≤ m → ‖W.s (shifted W ξ m y i + l*W.η)‖ ≤ K/2)
    (h2 : ∀ l, l < m → ‖W.s ((m-l:ℕ)*W.η)‖ * g l ≤ K/2 * g (l+1))
    (h3 : ∀ l, 0 < l → l ≤ m → ‖W.s (l*W.η)‖ * g l ≤ K/2 * g (l-1)) (x : ι → Bool) :
    ‖column W z ξ a m y w x‖ ≤ Distinct.trace z (m+1) * (K^a.length * M) := by
  unfold column action
  rw [Finset.mul_sum, Distinct.trace, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun k hk => ?_
  have hk := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have e : ‖twist z m * Complex.exp z ^ k‖ = Real.exp (z*(k-(((m+1:ℕ):ℝ)-1)/2)) := by
    have : twist z m * Complex.exp z ^ k = ((Real.exp (z*(k-(((m+1:ℕ):ℝ)-1)/2)) : ℝ) : ℂ) := by
      rw [twist, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h := ordered_bound hK hM hg hw k a h1 h2 h3 k hk x
  have h' := le_of_mul_le_mul_right h (hg k)
  calc _ = ‖twist z m * Complex.exp z ^ k‖ * ‖ordered W.s m W.η (shifted W ξ m y) a (slot k w) k x‖ := by
        rw [← norm_mul]; congr 1; ring
    _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le

end Column

/-- χ_D(z) of (3.23) is the trace of e^{zS^z} in dimension D. -/
theorem trace_chi (z : ℝ) (d : ℕ) : Distinct.trace z d = TBA.chi z d := by
  unfold TBA.chi
  split_ifs with h
  · subst h; simp [Distinct.trace]
  · rw [eq_div_iff (sinh_half_ne h), Distinct.trace_sinh]; congr 1; ring

/-- (3.21) with v = 1, from the Plücker relation of the column. -/
theorem fusion_one {ι : Type} [DecidableEq ι] {W : Q.Weights} {z : ℝ} {B : Frame ι} (h : B.Line W z) (hW : Physical W)
    (hw : W.s W.η ≠ 0) (D : ℕ) (hD : 1 ≤ D) (y : ℂ) :
    B.q W z D (y+W.η) * B.q W z D (y-W.η) =
      B.q W z (D+1) y * B.q W z (D-1) y + B.q W z 1 (y+D*W.η) * B.q W z 1 (y-D*W.η) := by
  have r := h.plucker hW hw (i := 0) (j := 1) (k := D) (l := D+1) (by decide) (by omega) (by omega) (y+((D:ℂ)+1)*W.η)
  have e1 : B.rev W z (y+((D:ℂ)+1)*W.η) 0 D = B.q W z D (y+W.η) := by
    rw [Frame.rev, show ((D:ℤ)-0).toNat = D by omega]; congr 1; push_cast; ring
  have e2 : B.rev W z (y+((D:ℂ)+1)*W.η) 1 (D+1) = B.q W z D (y-W.η) := by
    rw [Frame.rev, show ((D:ℤ)+1-1).toNat = D by omega]; congr 1; push_cast; ring
  have e3 : B.rev W z (y+((D:ℂ)+1)*W.η) 0 (D+1) = B.q W z (D+1) y := by
    rw [Frame.rev, show ((D:ℤ)+1-0).toNat = D+1 by omega]; congr 1; push_cast; ring
  have e4 : B.rev W z (y+((D:ℂ)+1)*W.η) 1 D = B.q W z (D-1) y := by
    rw [Frame.rev, show ((D:ℤ)-1).toNat = D-1 by omega]; congr 1; push_cast; ring
  have e5 : B.rev W z (y+((D:ℂ)+1)*W.η) D (D+1) = B.q W z 1 (y-D*W.η) := by
    rw [Frame.rev, show ((D:ℤ)+1-D).toNat = 1 by omega]; congr 1; push_cast; ring
  have e6 : B.rev W z (y+((D:ℂ)+1)*W.η) 0 1 = B.q W z 1 (y+D*W.η) := by
    rw [Frame.rev, show ((1:ℤ)-0).toNat = 1 by decide]; congr 1; push_cast; ring
  rw [e1, e2, e3, e4, e5, e6] at r
  rw [r]; ring

/-! ### The data for n temperature pairs -/

section Thermal
variable {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ)

/-- The variables β_i = λ_i/(2𝗌(η)). -/
def toBeta (W : Q.Weights) {n : ℕ} (lam : Fin n → ℂ) : Variables n := fun i => lam i / (2 * W.s W.η)

/-- The leading eigenvalue 𝒯_D(λ; y) of the column with n temperature pairs of displacements λ_i, the function of (3.20). -/
def colT (D : ℕ) (lam : Fin n → ℂ) (y : ℂ) : ℂ := (thermal hW hw z n).q D y (toBeta W lam)

/-- The reduced eigenvalues of (3.22) for pairs of dimension two: 𝒯̃_1 = 1 and 𝒯̃_D = 𝒯_D for D ≥ 2. -/
def redT (T : ℕ → (Fin n → ℂ) → ℂ → ℂ) (D : ℕ) (lam : Fin n → ℂ) (y : ℂ) : ℂ := if D = 1 then 1 else T D lam y

theorem toBeta_zero : toBeta W (0 : Fin n → ℂ) = 0 := by funext i; simp [toBeta]

theorem toBeta_analytic (lam : Fin n → ℂ) : AnalyticAt ℂ (fun l : Fin n → ℂ => toBeta W l) lam := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt _).div_const

include hw in
theorem shift_toBeta (lam : Fin n → ℂ) (i : Sites n) :
    shift W (toBeta W lam) i = if i.2 then -(W.η + lam i.1/2) else W.η + lam i.1/2 := by
  have e : W.s W.η * toBeta W lam i.1 = lam i.1/2 := by unfold toBeta; field_simp
  unfold shift; rw [e]

/-- One ball on which the line exists, is analytic and bounded. -/
theorem good_ball : ∃ ρ > 0, ∃ M : ℝ, 1 ≤ M ∧ ∀ lam ∈ Metric.ball (0 : Fin n → ℂ) ρ,
    ((thermal hW hw z n).frame (toBeta W lam)).Line W z ∧
      (∀ u, AnalyticAt ℂ (fun b => (thermal hW hw z n).w b u) (toBeta W lam)) ∧
      (∀ u, ‖(thermal hW hw z n).w (toBeta W lam) u‖ ≤ M) ∧ ∀ i, ‖shift W (toBeta W lam) i‖ ≤ ‖W.η‖ + 1 := by
  set A := thermal hW hw z n
  have hs : Tendsto (fun l : Fin n → ℂ => toBeta W l) (𝓝 0) (𝓝 0) := by
    have := (toBeta_analytic (W := W) n 0).continuousAt.tendsto; rwa [toBeta_zero] at this
  have h1 := hs.eventually A.line
  have h2 : ∀ᶠ l : Fin n → ℂ in 𝓝 0, ∀ u, AnalyticAt ℂ (fun b => A.w b u) (toBeta W l) :=
    hs.eventually (eventually_all.2 fun u => (A.analytic u).eventually_analyticAt)
  have h3 : ∀ᶠ l : Fin n → ℂ in 𝓝 0, ∀ u, ‖A.w (toBeta W l) u‖ ≤ 1 + ∑ u, ‖A.w 0 u‖ :=
    hs.eventually (eventually_all.2 fun u => by
      have h : ∀ᶠ b in 𝓝 (0 : Variables n), ‖A.w b u‖ < ‖A.w 0 u‖ + 1 :=
        (A.analytic u).continuousAt.norm.eventually_lt continuousAt_const (by simp)
      filter_upwards [h] with b hb
      have h' : ‖A.w 0 u‖ ≤ ∑ u, ‖A.w 0 u‖ :=
        Finset.single_le_sum (f := fun u => ‖A.w 0 u‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ u)
      change ‖A.w b u‖ ≤ 1 + ∑ u, ‖A.w 0 u‖
      linarith)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and (h2.and h3)).and (Metric.ball_mem_nhds 0 one_pos))
  refine ⟨ρ, hρ, 1 + ∑ u, ‖A.w 0 u‖, by have := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) => norm_nonneg (A.w 0 u); linarith,
    fun lam hl => ⟨(h lam hl).1.1, (h lam hl).1.2.1, (h lam hl).1.2.2, fun i => ?_⟩⟩
  have h5 := (h lam hl).2
  rw [dist_zero_right] at h5
  have h6 : ‖W.η + lam i.1/2‖ ≤ ‖W.η‖ + 1 := by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_div, Complex.norm_two]
    have := norm_le_pi_norm lam i.1
    linarith
  rw [shift_toBeta hw]
  split_ifs
  · rwa [norm_neg]
  · exact h6

theorem pairs_length : (pairs n).length = 2*n := by
  have h : ∀ l : List (Fin n), (l.product [false, true]).length = 2*l.length := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change (l.product [false, true]).length + 2 = _
      rw [ih, List.length_cons]; ring
  unfold pairs; rw [h, List.length_finRange]

/-- The growth needed of the weight: K = C₀ U_D, with a weight g on the auxiliary heights. -/
def Growth (W : Q.Weights) (t : ℝ) (U : ℕ → ℂ → ℝ) (C₀ : ℝ) : Prop :=
  ∀ (m : ℕ) (y : ℂ), |y.im| ≤ t → 0 ≤ C₀ * U (m+1) y ∧ ∃ g : ℕ → ℝ, (∀ l, 0 < g l) ∧
    (∀ ξ : ℂ, ‖ξ‖ ≤ ‖W.η‖ + 1 → ∀ l : ℕ, l ≤ m → ‖W.s ((ξ - y - m*W.η)/2 + l*W.η)‖ ≤ C₀ * U (m+1) y / 2) ∧
    (∀ l, l < m → ‖W.s ((m-l:ℕ)*W.η)‖ * g l ≤ C₀ * U (m+1) y / 2 * g (l+1)) ∧
    (∀ l, 0 < l → l ≤ m → ‖W.s (l*W.η)‖ * g l ≤ C₀ * U (m+1) y / 2 * g (l-1))

variable {z n}

/-- **(3.20)-(3.23) for n ≥ 1 temperature pairs**: every field of `ChainData` from the column of `ColumnTrace`, for a weight with
the bound `Growth`. -/
theorem chainData {ϕ : ℂ → ℂ} {t : ℝ} (hϕ : ϕ = Distinct.phi W) (hη : t * Complex.I = W.η) {U : ℕ → ℂ → ℝ} {C₀ : ℝ} (hn : 1 ≤ n)
    (hU : Growth W t U C₀) : ∃ ρ : ℝ, Column.ChainData ϕ t z (fun _ : Fin n => 1) (fun _ => 0) U ρ
      (colT hW hw z n) (redT n (colT hW hw z n)) ∧
      ∀ lam ∈ Metric.ball (0 : Fin n → ℂ) ρ, ((thermal hW hw z n).frame (toBeta W lam)).Line W z := by
  obtain ⟨ρ, hρ, M, hM, h⟩ := good_ball hW hw z n
  set A := thermal hW hw z n
  have first : ∀ lam ∈ Metric.ball (0 : Fin n → ℂ) ρ, ∀ y, colT hW hw z n 1 lam y =
      Column.remP ϕ (t * Complex.I) (fun _ => 1) (fun _ => 0) 1 lam y := fun lam hl y => by
    have h1 : colT hW hw z n 1 lam y = ∏ i, pair W y (toBeta W lam i) := ((h lam hl).1.one y).trans (vacuum_pairs W _ y)
    rw [h1]
    unfold Column.remP
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : W.s W.η * toBeta W lam i = lam i/2 := by unfold toBeta; field_simp
    change Distinct.phi W ((W.η + W.s W.η * toBeta W lam i) - y) * Distinct.phi W (-(W.η + W.s W.η * toBeta W lam i) - y) =
      Column.Qs ϕ (t * Complex.I) 1 (((0:ℝ):ℂ) - y + (t * Complex.I + lam i/2)) *
        Column.Qs ϕ (t * Complex.I) 1 (((0:ℝ):ℂ) - y - (t * Complex.I + lam i/2))
    rw [e, Column.Qs_one, Column.Qs_one, hϕ, hη]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have an : ∀ D (y : ℂ), ∀ lam ∈ Metric.ball (0 : Fin n → ℂ) ρ,
      AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ => colT hW hw z n D p.1 p.2) (lam, y) := fun D y lam hl => by
    match D with
    | 0 =>
      have : (fun p : (Fin n → ℂ) × ℂ => colT hW hw z n 0 p.1 p.2) = fun _ => 0 := funext fun p => congrFun (A.zero p.2) _
      rw [this]; exact analyticAt_const
    | m+1 =>
      have : (fun p : (Fin n → ℂ) × ℂ => colT hW hw z n (m+1) p.1 p.2) =
          fun p => column W z (shift W (toBeta W p.1)) (pairs n) m p.2 (A.w (toBeta W p.1)) A.x :=
        funext fun p => Frame.succ _ W z m p.2
      rw [this]
      have h1 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ => toBeta W p.1) (lam, y) :=
        (toBeta_analytic n lam).comp (f := Prod.fst) (x := (lam, y)) analyticAt_fst
      exact column_analytic W z (pairs n) m (ξ := fun p : (Fin n → ℂ) × ℂ => shift W (toBeta W p.1)) (y := Prod.snd)
        (w := fun p => A.w (toBeta W p.1)) (fun i => AnalyticAt.comp (g := fun b => shift W b i)
          (f := fun p : (Fin n → ℂ) × ℂ => toBeta W p.1) (x := (lam, y))
          (shift_analytic W (toBeta W lam) i) h1) analyticAt_snd
        (fun u => AnalyticAt.comp (g := fun b => A.w b u) (f := fun p : (Fin n → ℂ) × ℂ => toBeta W p.1) (x := (lam, y))
          ((h lam hl).2.1 u) h1) A.x
  refine ⟨ρ, ⟨hρ, first, fun lam hl D hD y => ?_, fun lam hl D hD y => ?_, fun lam hl D hD => ?_, fun D hD y => ?_,
    fun D hD y lam hl => ?_, fun D hD => ?_, M * C₀, fun D hD lam hl y hy => ?_⟩, fun lam hl => (h lam hl).1⟩
  · have := fusion_one (h lam hl).1 hW hw D (by omega) y
    rw [hη]; exact this
  · unfold redT
    split_ifs with h1
    · subst h1; rw [one_mul]; exact first lam hl y
    · rw [Column.remP_one (fun ν => by omega), mul_one]
  · have : Differentiable ℂ (colT hW hw z n D lam) := fun y => ((A.frame (toBeta W lam)).analytic W z D y).differentiableAt
    unfold redT
    split_ifs with h1
    · exact differentiable_const _
    · exact this
  · have h1 : colT hW hw z n D 0 y = _ := (congrArg (A.q D y) (toBeta_zero n)).trans (q_vacuum hW hw z n D y)
    rw [h1, trace_chi, mul_comm]
    congr 1
    rw [Finset.prod_congr rfl fun ν _ => by rw [Column.Qs_one, Column.Qs_one], Finset.prod_const, Finset.card_univ,
      Fintype.card_fin,
      hϕ, hη]
    unfold Distinct.gFactor
    simp
  · exact ((an D y lam hl).comp (f := fun l => (l, y))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.differentiableWithinAt
  · exact fun p hp => (an D p.2 p.1 hp.1).continuousAt.continuousWithinAt
  · obtain ⟨m, rfl⟩ : ∃ m, D = m+1 := ⟨D-1, by omega⟩
    obtain ⟨h0, g, g0, g1, g2, g3⟩ := hU m y hy
    have h1 : colT hW hw z n (m+1) lam y = column W z (shift W (toBeta W lam)) (pairs n) m y (A.w (toBeta W lam)) A.x :=
      Frame.succ _ W z m y
    have h2 := column_bound (W := W) (z := z) (ξ := shift W (toBeta W lam)) (a := pairs n) (y := y) h0 (zero_le_one.trans hM) g0
      (h lam hl).2.2.1 (fun i _ l hl' => g1 _ ((h lam hl).2.2.2 i) l hl') g2 g3 A.x
    rw [h1]
    refine h2.trans ?_
    rw [trace_chi, pairs_length]
    refine mul_le_mul_of_nonneg_left ?_ (chi_pos z hD).le
    have e : 2 * ∑ ν : Fin n, (fun _ => 1) ν = 2*n := by simp
    rw [e, mul_assoc, mul_pow M, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hM (by omega)) (pow_nonneg h0 _)

end Thermal

/-! ### The two weights with Δ ≥ 1 -/

/-- The growth of the weight u at Δ = 1. -/
theorem growth_line : Growth Q.rational 1 (fun D y => D + |y.re|) 3 := by
  intro m y hy
  have hη : Q.rational.η = Complex.I := rfl
  have hs : ∀ u, Q.rational.s u = u := fun _ => rfl
  have h0 := abs_nonneg y.re
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have e : 3 * (((m+1:ℕ):ℝ) + |y.re|) / 2 = 3/2 * (m + 1 + |y.re|) := by push_cast; ring
  simp only [hη, hs, e, Complex.norm_I]
  refine ⟨by positivity, fun _ => 1, fun _ => one_pos, fun ξ hξ l hl => ?_, fun l hl => ?_, fun l h1 hl => ?_⟩
  · have e1 : (ξ - y - m * Complex.I)/2 + l * Complex.I = (ξ - y + ((2*l - m : ℝ) : ℂ) * Complex.I)/2 := by push_cast; ring
    have h1 : ‖y‖ ≤ |y.re| + 1 := (Complex.norm_le_abs_re_add_abs_im y).trans (by linarith)
    have hl' : (l:ℝ) ≤ m := by exact_mod_cast hl
    have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    have h2 : ‖((2*l - m : ℝ) : ℂ) * Complex.I‖ ≤ m := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have h3 := (norm_add_le (ξ - y) (((2*l - m : ℝ) : ℂ) * Complex.I)).trans (add_le_add (norm_sub_le ξ y) le_rfl)
    rw [e1, norm_div, Complex.norm_two]
    linarith
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have : ((m-l:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.sub_le m l
    linarith
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have : (l:ℝ) ≤ m := by exact_mod_cast hl
    linarith

theorem norm_sin_le (u : ℂ) : ‖Complex.sin u‖ ≤ Real.exp |u.im| := by
  have e1 : ‖Complex.exp (u * Complex.I)‖ = Real.exp (-u.im) := by rw [Complex.norm_exp]; simp
  have e2 : ‖Complex.exp (-u * Complex.I)‖ = Real.exp u.im := by rw [Complex.norm_exp]; simp
  have h1 := Real.exp_le_exp.2 (le_abs_self u.im)
  have h2 := Real.exp_le_exp.2 (neg_le_abs u.im)
  have h3 := norm_sub_le (Complex.exp (-u * Complex.I)) (Complex.exp (u * Complex.I))
  rw [e1, e2] at h3
  unfold Complex.sin
  rw [norm_div, Complex.norm_two, norm_mul, Complex.norm_I, mul_one]
  linarith

/-- The growth of the weight sin u at Δ = cosh t in the strip |Im y| ≤ t. -/
theorem growth_circle {t : ℝ} (ht : 0 < t) :
    Growth (Q.trigonometric t) t (fun D _ => Real.exp (D * t / 2)) (2 * Real.exp (t+1)) := by
  intro m y hy
  have hη : (Q.trigonometric t).η = t * Complex.I := mul_comm _ _
  have hs : ∀ u, (Q.trigonometric t).s u = Complex.sin u := fun _ => rfl
  have hn : ‖(t:ℂ) * Complex.I‖ = t := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have him : ∀ (r : ℝ), ((r:ℂ) * (t * Complex.I)).im = r * t := fun r => by simp
  have e : 2 * Real.exp (t+1) * Real.exp (((m+1:ℕ):ℝ) * t / 2) / 2 = Real.exp (t + 1 + (m+1) * t / 2) := by
    rw [Real.exp_add (t+1)]; push_cast; ring
  simp only [hη, hs, e, hn]
  have hsin : ∀ r : ℝ, 0 ≤ r → ‖Complex.sin ((r:ℂ) * (t * Complex.I))‖ ≤ Real.exp (r * t) := fun r hr => by
    refine (norm_sin_le _).trans ?_
    rw [him, abs_of_nonneg (mul_nonneg hr ht.le)]
  refine ⟨by positivity, fun l => Real.exp (t * l * (m - l) / 2), fun _ => Real.exp_pos _, fun ξ hξ l hl => ?_, fun l hl => ?_,
    fun l h1 hl => ?_⟩
  · refine (norm_sin_le _).trans (Real.exp_le_exp.2 ?_)
    have hl' : (l:ℝ) ≤ m := by exact_mod_cast hl
    have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg l
    have e1 : ((ξ - y - m * (t * Complex.I))/2 + l * (t * Complex.I)).im = (ξ.im - y.im + (2*l - m) * t)/2 := by
      have : (ξ - y - m * (t * Complex.I))/2 + l * (t * Complex.I) = (ξ - y + ((2*l - m : ℝ) : ℂ) * (t * Complex.I))/2 := by
        push_cast; ring
      rw [this, Complex.div_ofNat_im, Complex.add_im, him, Complex.sub_im]
    have h2 := abs_le.1 ((Complex.abs_im_le_norm ξ).trans hξ)
    have h3 := abs_le.1 hy
    have h4 : (2*(l:ℝ) - m) * t ≤ m * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
    have h5 : -(m * t) ≤ (2*(l:ℝ) - m) * t := by nlinarith
    rw [e1, abs_le]
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
  · have h1 := hsin ((m-l:ℕ):ℝ) (Nat.cast_nonneg _)
    rw [Complex.ofReal_natCast] at h1
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hl.le]
    push_cast
    nlinarith
  · have h1' := hsin (l:ℝ) (Nat.cast_nonneg _)
    rw [Complex.ofReal_natCast] at h1'
    refine (mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub h1]
    push_cast
    nlinarith

theorem sη_line : Q.rational.s Q.rational.η = Complex.I := rfl
theorem sη_circle (t : ℝ) : (Q.trigonometric t).s (Q.trigonometric t).η = Complex.I * Real.sinh t := by
  change Complex.sin (Complex.I * t) = _
  rw [mul_comm, Complex.sin_mul_I, ← Complex.ofReal_sinh, mul_comm]

/-- **(3.20)-(3.23) at Δ = 1** for n ≥ 1 temperature pairs: all fields of `Column.ChainData` for the actual column. -/
theorem chainData_isotropic (z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ρ : ℝ, Column.ChainData Raw.phiR 1 z (fun _ : Fin n => 1) (fun _ => 0) (fun D y => D + |y.re|) ρ
      (colT Physical.linear Complex.I_ne_zero z n) (redT n (colT Physical.linear Complex.I_ne_zero z n)) := by
  obtain ⟨ρ, h, -⟩ := chainData (W := Q.rational) Physical.linear Complex.I_ne_zero (z := z) (ϕ := Raw.phiR) (t := 1) rfl
    (by rw [Complex.ofReal_one, one_mul]; rfl) hn growth_line
  exact ⟨ρ, h⟩

theorem trig_ne {t : ℝ} (ht : 0 < t) : (Q.trigonometric t).s (Q.trigonometric t).η ≠ 0 := by
  rw [sη_circle]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (Real.sinh_pos_iff.2 ht).ne')

/-- **(3.20)-(3.23) for Δ = cosh t > 1** and n ≥ 1 temperature pairs: all fields of `Column.ChainData` for the actual column, and
the period 2π of every 𝒯_D. -/
theorem chainData_easyAxis {t : ℝ} (ht : 0 < t) (z : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ρ : ℝ, Column.ChainData Raw.phiT t z (fun _ : Fin n => 1) (fun _ => 0) (fun D _ => Real.exp (D * t / 2)) ρ
        (colT (Physical.sin t) (trig_ne ht) z n) (redT n (colT (Physical.sin t) (trig_ne ht) z n)) ∧
      ∀ lam (D : ℕ) y,
        colT (Physical.sin t) (trig_ne ht) z n D lam (y + 2*π) = colT (Physical.sin t) (trig_ne ht) z n D lam y := by
  obtain ⟨ρ, h, -⟩ := chainData (W := Q.trigonometric t) (Physical.sin t) (trig_ne ht) (z := z) (ϕ := Raw.phiT) (t := t) rfl
    (mul_comm _ _) hn (growth_circle ht)
  refine ⟨ρ, h, fun lam D y => ?_⟩
  match D with
  | 0 => exact (congrFun (Branch.zero _ _) _).trans (congrFun (Branch.zero _ _) _).symm
  | m+1 =>
    have e : ∀ y, colT (Physical.sin t) (trig_ne ht) z n (m+1) lam y = _ := fun y => Frame.succ _ (Q.trigonometric t) z m y
    rw [e, e]
    have := column_flip (W := Q.trigonometric t) (c := π) (fun u => Complex.sin_sub_pi u) z
      (shift (Q.trigonometric t) (toBeta (Q.trigonometric t) lam)) (pairs n) m y
      ((thermal (Physical.sin t) (trig_ne ht) z n).w (toBeta (Q.trigonometric t) lam))
      (thermal (Physical.sin t) (trig_ne ht) z n).x
    rw [pairs_length, pow_mul, neg_one_sq, one_pow, one_mul] at this
    exact this

/-! ### The first line of (3.19) -/

open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant (leading leading_zero leading_analytic spinSum spinSum_pos)

/-- **The first line of (3.19)**: ∂_{[n]} log Λ = ∂_b^n (p(b,z) + bΔ) at zero, for all n, all real z and the physical
pressure p. -/
theorem cumulant_leading {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) {Δ : ℝ} (hΔ : W.c W.η = Δ) (z : ℝ) (n : ℕ) :
    Taylor.mixed n (fun β : Fin n → ℂ => Complex.log (leading hW hw z n β)) =
      ((iteratedDeriv n (fun b => Chain.press Δ b z + b * Δ) 0 : ℝ) : ℂ) := by
  have ha : AnalyticAt ℂ (fun β : Fin n → ℂ => Complex.log (leading hW hw z n β)) 0 :=
    (leading_analytic hW hw z n).clog (by rw [leading_zero]; exact Complex.ofReal_mem_slitPlane.2 (spinSum_pos z))
  rw [mixed_eq ha, Distinct.ColumnTrace.Charge.Grid.Cumulant.Unconditional.ordinary hW hw hΔ z n]
  have e : (fun b : ℝ => (Gibbs.Bond.pressure b Δ z : ℂ) + (b:ℂ) * Δ) = fun b => ((Chain.press Δ b z + b * Δ : ℝ) : ℂ) := by
    funext b; rw [press_eq]; push_cast; rfl
  rw [e, iteratedDeriv_ofReal]

/-- **The function Λ of (3.18)** as defined in `Column.LamV`, at λ_i = 2𝗌(η)β_i, is the eigenvalue `leading`. -/
theorem LamV_leading {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) (β : Fin n → ℂ) :
    Column.LamV (Distinct.phi W) W.η (fun _ => 1) (fun _ => 0) (redT n (colT hW hw z n)) (fun i => 2 * W.s W.η * β i) =
      leading hW hw z n β := by
  have e : toBeta W (fun i => 2 * W.s W.η * β i) = β := by
    funext i; unfold toBeta; field_simp
  have h2 : redT n (colT hW hw z n) 2 (fun i => 2 * W.s W.η * β i) 0 = (thermal hW hw z n).q 2 0 β := by
    change (thermal hW hw z n).q 2 0 (toBeta W fun i => 2 * W.s W.η * β i) = _
    rw [e]
  unfold Column.LamV leading Distinct.gFactor
  rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_inv_mul, inv_pow]
  congr 3

#print axioms mixed_eq
#print axioms chainData_isotropic
#print axioms chainData_easyAxis
#print axioms cumulant_leading
#print axioms LamV_leading
end XXZ.AnnalsGibbs.TBA.Bridge
end
