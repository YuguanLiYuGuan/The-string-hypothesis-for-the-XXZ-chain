import XXZ.PhaseFourGAngleWindowBranches

/-! Step 70, step70_det.md §5.2. Sum (17) along a string before
estimating the omitted-root potential. Interior members have
multiplicity at most two, independently of the string length. -/
noncomputable section
open Real Set Filter
namespace XXZ.Step70.Angles.Gaps

def lambdaAt (H U : ℕ → ℝ) (h : ℕ) := H h - U h - U (h+1)

def Balance (u : ℕ) (g H U B : ℕ → ℝ) (δ : ℝ) : Prop :=
  g 0 = 0 ∧ ∀ h : ℕ, h+1 < u →
    |g (h+1) - g h -
      (H h - H (h+1) + (U (h+2)-U h) + (B (h+2)-B h))| ≤ δ

def errorAt (g H U B : ℕ → ℝ) (h : ℕ) :=
  g h + lambdaAt H U h - lambdaAt H U 0 - (B h+B (h+1)-B 0-B 1)

variable {u k : ℕ} {g H U B : ℕ → ℝ} {δ : ℝ}

theorem Balance.partial_sum (h : Balance u g H U B δ) (hk : k < u) :
    |errorAt g H U B k| ≤ k*δ := by
  induction k with
  | zero => simp [errorAt,h.1]
  | succ k ih =>
    have he : errorAt g H U B (k+1) = errorAt g H U B k +
        (g (k+1) - g k - (H k - H (k+1) + (U (k+2)-U k) + (B (k+2)-B k))) := by
      simp only [errorAt,lambdaAt]
      ring
    rw [he,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add (ih (by omega)) (h.2 k hk))


def earlierCost (B : ℕ → ℝ) (i : ℕ) := if i=0 then 0 else |B i|

theorem earlierCost_sum (B : ℕ → ℝ) (u : ℕ) :
    (∑ i ∈ Finset.range u, earlierCost B i) ≤ ∑ i ∈ Finset.range u, |B (i+1)| := by
  cases u with
  | zero => simp
  | succ u =>
    rw [Finset.sum_range_succ',Finset.sum_range_succ (fun i => |B (i+1)|) u]
    simp only [earlierCost,Nat.succ_ne_zero,ite_false,ite_true,add_zero]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem Balance.point_bound (h : Balance u g H U B δ) (hδ : 0 ≤ δ) (hk : k < u) :
    |g k + lambdaAt H U k - lambdaAt H U 0| ≤
      earlierCost B k + |B (k+1)| + |B 0| + |B 1| + u*δ := by
  have hu : 0 ≤ (u:ℝ)*δ := by positivity
  by_cases h0 : k=0
  · subst k
    simp only [h.1,zero_add,sub_self,abs_zero,earlierCost,ite_true]
    positivity
  have he := abs_le.mp ((h.partial_sum hk).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) hδ))
  unfold errorAt at he
  rw [earlierCost,ite_eq_right h0,abs_le]
  constructor <;> linarith [abs_le.mp (le_refl |B k|),abs_le.mp (le_refl |B (k+1)|),
    abs_le.mp (le_refl |B 0|),abs_le.mp (le_refl |B 1|)]

def omittedCost (u : ℕ) (B : ℕ → ℝ) :=
  2 * (∑ i ∈ Finset.range u, |B (i+1)|) + u*(|B 0| + |B 1|)

theorem Balance.string_bound (h : Balance u g H U B δ) (hδ : 0 ≤ δ) :
    |(∑ i ∈ Finset.range u, (g i + lambdaAt H U i)) - u * lambdaAt H U 0| ≤
      omittedCost u B + (u:ℝ)^2 * δ := by
  let F i := g i + lambdaAt H U i - lambdaAt H U 0
  have ht := (Finset.abs_sum_le_sum_abs F (Finset.range u)).trans
    (Finset.sum_le_sum fun i hi => h.point_bound hδ (Finset.mem_range.mp hi))
  simp only [F,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at ht
  rw [Finset.sum_add_distrib]
  refine ht.trans ?_
  unfold omittedCost
  linarith [earlierCost_sum B u]

theorem endpoint_average {F : ℕ → ℝ} (he : F u = F 0) :
    (∑ i ∈ Finset.range u, (F i+F (i+1))/2) = ∑ i ∈ Finset.range u, F i := by
  have ht := Finset.sum_range_succ' F u
  rw [Finset.sum_range_succ F u,he] at ht
  rw [← Finset.sum_div,Finset.sum_add_distrib]
  linarith

theorem Balance.string_average (h : Balance u g H U B δ) (hδ : 0 ≤ δ)
    (he : lambdaAt H U u = lambdaAt H U 0) :
    |(∑ i ∈ Finset.range u, (g i + (lambdaAt H U i + lambdaAt H U (i+1))/2)) -
      u * lambdaAt H U 0| ≤ omittedCost u B + (u:ℝ)^2 * δ := by
  rw [Finset.sum_add_distrib,endpoint_average he,← Finset.sum_add_distrib]
  exact h.string_bound hδ

end XXZ.Step70.Angles.Gaps

end

/-! Step 70, step70_det.md §5.2. Verify the identity relating the
unshifted and twice-shifted logarithmic potentials using the actual
coordinate X(w). Sum over one row and cancel the interior terms. -/
noncomputable section
open Real Set Filter
open scoped ComplexConjugate
namespace XXZ.Step70.Angles.Gaps

variable {x θ α a : ℝ} {U : ℂ → ℝ} {r : DetRow}

theorem product_shift (x θ a : ℝ) :
    detX x (θ-a) * detX x (θ+a) = (detX x θ - detX 0 a)^2 := by
  unfold detX
  rw [diff_sinh_sq,mul_pow]
  push_cast
  congr 3 <;> ring

theorem log_shift (hx : 0 < x) (θ a : ℝ) :
    logAt (θ-a) x + logAt (θ+a) x = 2 * log ‖detX x θ - detX 0 a‖ := by
  have h (φ : ℝ) : ‖detX x φ‖ ≠ 0 := by
    have h1 := detX_ne hx.le (le_refl 0) hx.ne' φ 0
    exact norm_ne_zero_iff.mpr (by simpa [detX] using h1)
  rw [logAt,logAt,← Real.log_mul (h _) (h _),← norm_mul,product_shift,norm_pow,Real.log_pow]
  norm_num

theorem detX_cosh (x θ : ℝ) :
    detX x θ = (Complex.cosh ((x:ℂ)+θ*Complex.I)-1)/2 := by
  let z := ((x:ℂ)+θ*Complex.I)/2
  have h := Complex.cosh_two_mul z
  rw [Complex.cosh_sq,show 2*z=(x:ℂ)+θ*Complex.I by unfold z; ring] at h
  change Complex.sinh z ^ 2 = _
  rw [h]
  ring

theorem detX_period (x θ : ℝ) (m : ℤ) : detX x (θ+m*(2*π)) = detX x θ := by
  rw [detX_cosh,detX_cosh]
  have he : (x:ℂ) + ((θ + m*(2*π):ℝ):ℂ)*Complex.I =
      ((x:ℂ) + θ*Complex.I) + m*(2*π*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.cosh_periodic.int_mul m _]

theorem detX_conj (x θ : ℝ) : detX x (-θ) = conj (detX x θ) := by
  rw [detX_cosh,detX_cosh]
  simp [← Complex.cosh_conj,map_ofNat]

def Lambda (U : ℂ → ℝ) (x a θ : ℝ) :=
  2*logAt θ x - U (detX x (θ-a)) - U (detX x (θ+a))

def shifted (U : ℂ → ℝ) (x a θ : ℝ) :=
  (U (detX x (θ-2*a)) + U (detX x (θ+2*a))) / 2

def original (U : ℂ → ℝ) (x a θ : ℝ) :=
  2*log ‖detX x θ - detX 0 a‖ - U (detX x θ)

theorem point_identity (U : ℂ → ℝ) (hx : 0 < x) (θ a : ℝ) :
    original U x a θ =
      shifted U x a θ + (Lambda U x a (θ-a) + Lambda U x a (θ+a))/2 := by
  rw [original,← log_shift hx,shifted,Lambda,Lambda,
    show θ-a-a = θ-2*a by ring,sub_add_cancel,add_sub_cancel_right,show θ+a+a = θ+2*a by ring]
  ring

theorem Lambda_reflected (hU : ∀ z, U (conj z) = U z) (x a θ : ℝ) (m : ℤ) :
    Lambda U x a (-θ + m*(2*π)) = Lambda U x a θ := by
  rw [Lambda,Lambda,logAt,logAt,
    show -θ + m*(2*π) - a = -(θ+a) + m*(2*π) by ring,
    show -θ + m*(2*π) + a = -(θ-a) + m*(2*π) by ring,
    detX_period,detX_period,detX_period,detX_conj,detX_conj,detX_conj,hU,hU]
  rw [Complex.norm_conj]
  ring


def edgeAngle (r : DetRow) (α : ℝ) (i : ℕ) :=
  r.phase + (2*(i:ℝ)-r.len)*(π*α)

def nodeLog (r : DetRow) (α x : ℝ) (i : ℕ) :=
  2*logAt (edgeAngle r α i) x

def nodePotential (U : ℂ → ℝ) (r : DetRow) (α x : ℝ) (i : ℕ) :=
  U (detX x (edgeAngle r α i - π*α))

theorem row_lambda (U : ℂ → ℝ) (r : DetRow) (α x : ℝ) (i : ℕ) :
    lambdaAt (nodeLog r α x) (nodePotential U r α x) i =
      Lambda U x (π*α) (edgeAngle r α i) := by
  have h : edgeAngle r α (i+1) - π*α = edgeAngle r α i + π*α := by
    unfold edgeAngle
    push_cast
    ring
  rw [lambdaAt,nodeLog,nodePotential,nodePotential,h,Lambda]

theorem lambda_end {m : ℤ} (hr : r.phase = π*m) (hU : ∀ z, U (conj z) = U z) (α x : ℝ) :
    lambdaAt (nodeLog r α x) (nodePotential U r α x) r.len =
      lambdaAt (nodeLog r α x) (nodePotential U r α x) 0 := by
  have he : edgeAngle r α r.len = -edgeAngle r α 0 + m*(2*π) := by
    rw [edgeAngle,edgeAngle,hr,Nat.cast_zero]
    ring
  rw [row_lambda,row_lambda,he,Lambda_reflected hU]

theorem string_comparison {g B : ℕ → ℝ} {δ : ℝ} {m : ℤ}
    (hr : r.phase = π*m) (hU : ∀ z, U (conj z) = U z) (hx : 0 < x) (hδ : 0 ≤ δ)
    (h : Balance r.len g (nodeLog r α x) (nodePotential U r α x) B δ) :
    |(∑ i ∈ Finset.range r.len, (g i + original U x (π*α) (r.member α i))) -
      ((∑ i ∈ Finset.range r.len, shifted U x (π*α) (r.member α i)) +
        r.len*Lambda U x (π*α) (r.endpoint α))| ≤ omittedCost r.len B + (r.len:ℝ)^2*δ := by
  let L := lambdaAt (nodeLog r α x) (nodePotential U r α x)
  have h0 : L 0 = Lambda U x (π*α) (r.endpoint α) := by
    rw [show L 0 = _ from row_lambda U r α x 0,
      show edgeAngle r α 0 = r.endpoint α by rw [edgeAngle,DetRow.endpoint,Nat.cast_zero]; ring]
  have he (i : ℕ) :
      g i + original U x (π*α) (r.member α i) =
        shifted U x (π*α) (r.member α i) + (g i + (L i+L (i+1))/2) := by
    have h1 : r.member α i - π*α = edgeAngle r α i := by
      rw [DetRow.member,edgeAngle]
      ring
    have h2 : r.member α i + π*α = edgeAngle r α (i+1) := by
      rw [DetRow.member,edgeAngle]
      push_cast
      ring
    simp only [L,row_lambda,point_identity U hx,h1,h2]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,add_sub_add_left_eq_sub,← h0]
  exact h.string_average hδ (lambda_end hr hU α x)

end XXZ.Step70.Angles.Gaps

end
