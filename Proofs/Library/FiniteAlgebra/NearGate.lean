import XXZ.PhaseThreeNear

/-! Step 65, limits §1. For the endpoint sum a coarse bound suffices.
For each variable on the unit circle, bound the two sweeps of the
gate formula of Step37Transfer. Parseval's identity then bounds each
coefficient used in the word family of step 14. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Arithmetic.Near
open Step33 Step37

variable {L : ℕ}

private theorem row_le_aux {t c : ℂ} (ht : ‖t‖ = 1) (hc : ‖c‖ ≤ 2)
    (l : List (Fin L)) (u v : Conf L) :
    ‖(l.map (gate 1 t c)).prod u v‖ ≤ (4:ℝ)^l.length := by
  induction l generalizing u with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply,List.length_nil,pow_zero]
    split <;> simp
  | cons j l ih =>
    let S : Finset (Conf L) := {u, bondFlip j u}
    let B := (l.map (gate 1 t c)).prod
    have hS : S.card ≤ 2 := by
      unfold S
      exact (Finset.card_insert_le _ _).trans (by simp)
    have h (k : Conf L) (hk : k ∉ S) : gate 1 t c j u k * B k v = 0 := by
      have h₁ : u ≠ k := fun e => hk (by simp [S, e])
      have h₂ : u ≠ bondFlip j k := fun e => hk (by
        simp [S,(tr_eq_bondFlip_comm _ _ _).mp e])
      rw [tr_gate_apply,ite_eq_right h₁,ite_eq_right h₂,zero_mul]
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply,List.length_cons,pow_succ]
    rw [← sum_subset (subset_univ S) (fun k _ hk => h k hk)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S, (2:ℝ) * 4^l.length := by
        apply sum_le_sum
        intro k _
        rw [norm_mul]
        refine mul_le_mul ?_ (ih k) (norm_nonneg _) (by norm_num)
        rw [tr_gate_apply]
        split_ifs <;> first | exact hc | norm_num [ht]
      _ = (S.card:ℝ) * (2 * 4^l.length) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 2 * (2 * 4^l.length) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
      _ = _ := by ring

theorem row_le {t c : ℂ} (ht : ‖t‖ = 1) (hc : ‖c‖ ≤ 2) (u v : Conf L) :
    ‖row 1 t c u v‖ ≤ (4:ℝ)^L := by
  simpa only [row,List.map_ofFn,List.length_ofFn,Function.comp_def] using!
    row_le_aux ht hc (List.ofFn (fun i : Fin L => i)) u v

theorem doubleRow_le {t c : ℂ} (ht : ‖t‖ = 1) (hc : ‖c‖ ≤ 2) (u v : Conf L) :
    ‖doubleRow 1 t c u v‖ ≤ (2:ℝ)^(5*L+1) := by
  rw [doubleRow,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Conf L, ((4:ℝ)^L * 4^L) := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul,Matrix.transpose_apply]
      exact mul_le_mul (row_le ht hc _ _) (row_le ht hc _ _) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_finset,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat, show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_add]
      congr 1
      omega

theorem transfer_le (n : ℕ) {x t : ℂ} (hx : ‖x‖ = 1) (ht : ‖t‖ = 1) (u v : Word n) :
    ‖tr_ev x t (transferPoly n u v)‖ ≤ (2:ℝ)^(10*n+2) := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (1 - x*t + t^2) (by decide : 0 < 2)
  have hb : ‖c‖ ≤ 2 := by
    have h := norm_add_le (1 - x*t) (t^2)
    have h' := norm_sub_le (1:ℂ) (x*t)
    rw [← hc, norm_pow,norm_pow,ht] at h
    rw [norm_one,norm_mul,hx,ht] at h'
    nlinarith
  change ‖(transferPoly n).map (tr_ev x t) u v‖ ≤ _
  rw [tr_transferPoly_ev _ _ _ hc,tr_transfer_apply]
  refine (norm_add_le _ _).trans ((add_le_add (doubleRow_le ht hb _ _)
    (doubleRow_le ht hb _ _)).trans ?_)
  rw [show 10*n+2 = 5*(2*n)+1+1 by omega,pow_succ _ (5*(2*n)+1)]
  linarith

theorem coeff_le_of_circle (p : ℂ[X]) {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖p.eval z‖ ≤ B) (i : ℕ) : ‖p.coeff i‖ ≤ B := by
  by_cases h : i ∈ p.support
  · have hsq : ‖p.coeff i‖^2 ≤ B^2 := by
      refine (single_le_sum (f := fun j => ‖p.coeff j‖^2) (fun _ _ => sq_nonneg _) h).trans ?_
      rw [p.sum_sq_norm_coeff_eq_circleAverage]
      apply Real.circleAverage_mono_on_of_le_circle
      · exact ContinuousOn.circleIntegrable' (by fun_prop)
      intro z hz
      have h' := hp z (by simpa [Metric.mem_sphere] using hz)
      exact pow_le_pow_left₀ (norm_nonneg _) h' _
    nlinarith
  · rw [notMem_support_iff.mp h,norm_zero]
    exact hb

theorem transferCoeff_le (n j : ℕ) {x : ℂ} (hx : ‖x‖ = 1) (u v : Word n) :
    ‖eval₂RingHom (algebraMap ℚ ℂ) x (transferCoeff n j u v)‖ ≤ (2:ℝ)^(10*n+2) := by
  let φ := eval₂RingHom (algebraMap ℚ ℂ) x
  change ‖φ ((transferPoly n u v).coeff j)‖ ≤ _
  rw [← coeff_map]
  apply coeff_le_of_circle _ (by positivity)
  intro t ht
  rw [eval_map]
  exact transfer_le n hx ht u v

end XXZ.Arithmetic.Near
