import StringsIX.ImpxIXEnds

/-! One-ended convergence follows from the marginal comparison.
Two-ended convergence additionally uses the decay of the covariance.
Both estimates are the cited finite spin-chain statements already used
in CompactIXCited, with no thermodynamic hypothesis on the impurity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {b z Δ : ℝ} {k : ℕ} {P Q : ChainOp}

def EndLimits (H : Product.State) : Prop :=
  ∀ P Q : ChainOp, Side false P → Side true Q →
    ∃ a : ℂ, Tendsto (fun R => mean (H R) (P R * Q R)) atTop (𝓝 a)

theorem prefix_limit (h : BergamaschiChen (linkTemperature b z Δ))
    (hk : 0 < k) (X : Product.Physical k) :
    ∃ a : ℂ, Tendsto (fun n => mean (freeExponent b z Δ (k+n)) (leftPart false k n X))
      atTop (𝓝 a) := by
  obtain ⟨C,g,K,m,t,hC,hg,hK,hm,ht,_,h⟩ := h
  have hs := h _ (nearby_links b z Δ).self_of_nhds
  let δ := min (m * Real.log 2) (g * t)
  let D := max 2 (K*(1+C))
  have hδ : 0 < δ := lt_min (mul_pos hm (Real.log_pos (by norm_num))) (mul_pos hg ht)
  have hf : Tendsto (fun n : ℕ => (n+2)/2) atTop atTop := by
    refine tendsto_atTop.2 (fun a => ?_)
    filter_upwards [eventually_ge_atTop (2*a)] with n hn
    omega
  suffices ha : ∃ a : ℂ, Tendsto (fun n => mean (freeExponent b z Δ (k+(n+2)))
      (leftPart false k (n+2) X)) atTop (𝓝 a) from
    ha.imp fun _ ht => (tendsto_add_atTop_iff_nat 2).mp ht
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0' _ ?_ ((exp_decay (D*‖X‖) hδ).comp hf)
  intro n p hnp
  rw [dist_eq_norm]
  change ‖_ - _‖ ≤ D*‖X‖*Real.exp (-δ*(((n+2)/2:ℕ):ℝ))
  rcases hnp.eq_or_lt with rfl|hlt
  · rw [sub_self,norm_zero]
    unfold D
    positivity
  rw [mul_right_comm]
  exact (hs k (n+2) (p+2) hk (by omega) (by omega) X).trans
    (mul_le_mul_of_nonneg_right (marginal_decay hC hg hK hm ht _ _ (by omega) (by omega)) (norm_nonneg X))

theorem side_limit (h : BergamaschiChen (linkTemperature b z Δ)) {r : Bool}
    (hp : Side r P) :
    ∃ a : ℂ, Tendsto (fun n => mean (freeExponent b z Δ n) (P n)) atTop (𝓝 a) := by
  unfold Side at hp
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop 0).and hp).exists
  cases r with
  | false =>
    obtain ⟨a,ha⟩ := prefix_limit h hk (P k)
    refine ⟨a,?_⟩
    apply (tendsto_add_atTop_iff_nat k).mp
    apply ha.congr
    intro n
    change mean _ (leftPart false k n (P k)) =
      mean (freeExponent b z Δ (n+k)) (P (n+k))
    rw [Nat.add_comm n k,he n]
  | true =>
    obtain ⟨a,ha⟩ := prefix_limit h hk ((reflect k).symm (P k))
    refine ⟨a,?_⟩
    apply (tendsto_add_atTop_iff_nat k).mp
    apply ha.congr
    intro n
    change mean _ (leftPart false k n ((reflect k).symm (P k))) =
      mean (freeExponent b z Δ (n+k)) (P (n+k))
    rw [Nat.add_comm n k,he n]
    rw [← reflect_mean b z Δ (leftPart false k n _)]
    change mean _ (reflect _ (join false _ (1:Product.Physical n))) = _
    rw [reflect_join,map_one,AlgEquiv.apply_symm_apply]
    rfl

theorem end_limits (h : BergamaschiChen (linkTemperature b z Δ)) :
    EndLimits (freeExponent b z Δ) := by
  intro P Q hp hq
  obtain ⟨a,ha⟩ := side_limit h hp
  obtain ⟨b',hb⟩ := side_limit h hq
  obtain ⟨C,g,_,_,_,hC,hg,_,_,_,hc,_⟩ := h
  have hcorr := hc _ (nearby_links b z Δ).self_of_nhds
  unfold Side at hp
  obtain ⟨k,hk,hp,hq⟩ := ((eventually_gt_atTop 0).and (hp.and (right_eq hq))).exists
  let H := freeExponent b z Δ
  have hd : Tendsto (fun n => mean (H n) (P n*Q n)-mean (H n) (P n)*mean (H n) (Q n))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => n-k-k+1) atTop atTop := by
      refine tendsto_atTop.2 (fun a => ?_)
      filter_upwards [eventually_ge_atTop (a+2*k)] with n hn
      omega
    refine squeeze_zero_norm' ?_ ((exp_decay (C*‖P k‖*‖Q k‖) hg).comp ht)
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    have h1 : OnPrefix k (P n)ᴴ ∧ ‖(P n)ᴴ‖ ≤ ‖P k‖ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
      rw [hp]
      change OnPrefix k (join false _ (1:Product.Physical m))ᴴ ∧ _
      rw [join_adjoint,conjTranspose_one]
      refine ⟨⟨m,rfl,(P k)ᴴ,rfl⟩,?_⟩
      rw [Matrix.l2_opNorm_conjTranspose]
      exact (norm_join false (P k) (1:Product.Physical m)).trans_eq (by rw [norm_one,mul_one])
    have h2 : OnSuffix (n-k) (Q n) ∧ ‖Q n‖ ≤ ‖Q k‖ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
      rw [hq,Nat.add_sub_cancel]
      exact ⟨⟨k,rfl,Q k,rfl⟩,(norm_join false (1:Product.Physical m) (Q k)).trans_eq
        (by rw [norm_one,one_mul])⟩
    have hc' := hcorr n k (n-k) hk (by omega) (by omega) _ _ h1.1 h2.1
    rw [Gibbs.connected,conjTranspose_conjTranspose] at hc'
    refine hc'.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1.2 hC.le) h2.2
      (norm_nonneg _) (by positivity)
  refine ⟨a*b',?_⟩
  simpa only [H,sub_add_cancel,zero_add] using hd.add (ha.mul hb)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.prefix_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.side_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.end_limits

section
variable {d R : ℕ} {A : JointOp d} {H : Product.State}

def column (R : ℕ) (k : Fin d) : Matrix (Basis R d) (Spins R) ℂ :=
  Matrix.of fun p i => if p = (i,k) then 1 else 0

theorem column_iso (R : ℕ) (k : Fin d) : (column R k)ᴴ * column R k = 1 := by
  ext i j
  simp [column,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem column_norm (R : ℕ) (k : Fin d) : ‖column R k‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (column R k)
  rw [column_iso,norm_one] at h
  nlinarith [norm_nonneg (column R k)]

def costWeight (v : Fin d → ℂ) := ∑ k, ‖v k‖

theorem compression (v : Fin d → ℂ) (A : Big d R) :
    partialTrace v A = ∑ k, v k • ((column R k)ᴴ * A * column R k) := by
  ext i j
  simp only [partialTrace,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro k _
  simp [Matrix.mul_apply,column,mul_ite,ite_mul]

theorem partial_bound (v : Fin d → ℂ) (A : Big d R) :
    ‖partialTrace v A‖ ≤ costWeight v * ‖A‖ := by
  rw [compression,costWeight,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [column_norm,mul_one]
  exact (Matrix.l2_opNorm_mul _ _).trans_eq (by rw [Matrix.l2_opNorm_conjTranspose,column_norm,one_mul])

def eval (H : Product.State) (v : Fin d → ℂ) (R : ℕ) : Big d R →ₗ[ℂ] ℂ where
  toFun A := Centered.mean (H R) (partialTrace v A)
  map_add' A B := by
    have he : partialTrace v (A+B) = partialTrace v A + partialTrace v B := by
      ext i j
      simp [partialTrace,mul_add,sum_add_distrib]
    rw [he,Centered.mean,Centered.mean,Centered.mean,Matrix.mul_add,trace_add]
  map_smul' c A := by
    have he : partialTrace v (c • A) = c • partialTrace v A := by
      ext i j
      simp [partialTrace,Finset.mul_sum,mul_left_comm]
    rw [he,Centered.mean,Centered.mean,mul_smul_comm,trace_smul,RingHom.id_apply]

theorem eval_le (h : IsSelfAdjoint (H R)) (v : Fin d → ℂ) (A : Big d R) :
    ‖eval H v R A‖ ≤ costWeight v * ‖A‖ :=
  (norm_state_trace h _).trans (partial_bound v A)

theorem eval_atom (H : Product.State) (v : Fin d → ℂ) (P Q : ChainOp)
    (D : Square (Fin d) ℂ) (R : ℕ) :
    eval H v R (atom P Q D R) = (∑ k, v k * D k k) * Centered.mean (H R) (P R * Q R) := by
  have he : partialTrace v (atom P Q D R) = (∑ k, v k * D k k) • (P R * Q R) := by
    ext x y
    simp only [partialTrace,atom,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    simp [Matrix.mul_apply,extend,onSecond,Fintype.sum_prod_type,Matrix.blockDiagonal_apply,
      ite_mul,mul_ite,mul_assoc,mul_comm]
  change (state (H R) * partialTrace v (atom P Q D R)).trace = _
  rw [he,mul_smul_comm,trace_smul]
  rfl

theorem Local.converges (h : EndLimits H) (v : Fin d → ℂ) (ha : Local A) :
    ∃ a : ℂ, Tendsto (fun R => eval H v R (A R)) atTop (𝓝 a) := by
  unfold Local at ha
  induction ha using Submodule.span_induction with
  | mem X hx =>
    change Simple X at hx
    obtain ⟨P,Q,D,hp,hq,he⟩ := hx
    obtain ⟨a,ht⟩ := h P Q hp hq
    refine ⟨_,(ht.const_mul (∑ k, v k * D k k)).congr' ?_⟩
    filter_upwards [he] with R hR
    rw [hR,eval_atom]
  | zero => exact ⟨0,by simp⟩
  | add X Y _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a+b,by simpa only [Pi.add_apply,map_add] using ha.add hb⟩
  | smul z X _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨z*a,by simpa only [Pi.smul_apply,map_smul,smul_eq_mul] using ha.const_mul z⟩

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.partial_bound
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.eval_le
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Local.converges
end
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
