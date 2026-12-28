import XXZ.PhaseThreeChartMaps

/-! Leading coefficients and the two conventions at the omitted degree,
also at δ=0 where the original T need not remain finite. -/
noncomputable section
open Polynomial Complex Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {η : ℂ} {R Z V : ℂ[X]}

theorem top_comp (hr : R.Monic) (hz : Z.Monic) (hm : 0 < Z.natDegree) (j : ℕ)
    (hv : V.natDegree ≤ j) :
    (R * V.comp Z).coeff (R.natDegree + j*Z.natDegree) = V.coeff j := by
  by_cases hn : V = 0
  · simp [hn]
  have he := natDegree_mul hr.ne_zero (comp_ne hm hn)
  rw [natDegree_comp] at he
  rcases hv.eq_or_lt with h|h
  · rw [←h,←he,coeff_natDegree,leadingCoeff_mul,hr.leadingCoeff,
      leadingCoeff_comp hm.ne',hz.leadingCoeff,one_pow,one_mul,mul_one,coeff_natDegree]
  rw [coeff_eq_zero_of_natDegree_lt (he.trans_lt (Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_right h hm) _)),coeff_eq_zero_of_natDegree_lt h]

theorem qdata (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) (x : Param n m k r) (d : ℕ) :
    (q0 d x).Monic ∧ (q0 d x).natDegree=n-r*m := by
  obtain ⟨hb,hb'⟩ := Nearby.first_monic x.2.1
  obtain ⟨hz,hz'⟩ := lambda_lead hm d
  obtain ⟨hR,hR'⟩ := monic_degree x.1
  have hp := lambda_pos hm d
  refine ⟨hR.mul (by rw [Monic,leadingCoeff_comp hp.ne',hb.leadingCoeff,hz.leadingCoeff,one_pow,mul_one]),?_⟩
  rw [q0,natDegree_mul hR.ne_zero
    (comp_ne hp hb.ne_zero),natDegree_comp,hz',hb',hR',Nat.sub_mul]
  have := Nat.mul_le_mul_right m hr; omega

theorem small_mul_left {p : ℕ} (h : V.degree < p) (t : ℂ) :
    (C t*V).degree < p := (small_mul (show (C t).natDegree ≤ 0 by simp)
      h).trans_le (by rw [zero_add])

theorem qdata_move (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) (x : Param n m k r)
    (w : Normal n m k r) (d : ℕ) (t : ℂ) :
    (qMove w d t x).Monic ∧ (qMove w d t x).natDegree=n-r*m := by
  obtain ⟨ha,hb⟩ := qdata hm hk hr x d
  have he : (C t * leftMap w x.2.2).degree < (q0 d x).degree := by
    rw [degree_eq_natDegree ha.ne_zero,hb]
    exact small_mul_left (mem_degreeLT.mp (w x.2.2).1.property) _
  exact ⟨ha.add_of_left he,(natDegree_add_eq_left_of_degree_lt he).trans hb⟩

theorem tdata (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k) (x : Param n m k r) (d : ℕ)
    (η : ℂ) :
    (t0 d η x).natDegree ≤ n+r*m ∧
    (t0 d η x).coeff (n-r*m) = 0 ∧
    (0 < r → (t0 d η x).coeff (n+r*m) = (-1:ℂ)^d * (factor m d r η)⁻¹) := by
  have hc : (q0 d x).coeff (n-r*m) = 1 := by
    obtain ⟨h,h'⟩ := qdata hm hk hr x d
    rw [←h',h.coeff_natDegree]
  have h₁ := (monic_degree x.1).2
  have h₂ := (lambda_lead hm d).2
  have ht : (monic x.1).natDegree+(k+r)*(orbitLambda m d).natDegree = n+r*m := by
    rw [h₁,h₂,Nat.add_mul]; omega
  have hv : (v0 d η x).natDegree ≤ k+r := moveV_bound _ _ _ _ _ _
  refine ⟨natDegree_mul_le.trans ?_,fixCoeff_zero hc _,fun h => ?_⟩
  · rw [natDegree_comp,←ht];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hv) _
  rw [t0,←ht,top_comp (monic_degree x.1).1 (lambda_lead hm d).1 (lambda_pos hm d) _ hv]
  exact moveV_top _ h _ _

theorem tdata_move (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k)
    (w : Normal n m k r) (d : ℕ) (η t : ℂ) (x : Param n m k r) :
    (tMove w d η t x).natDegree ≤ n+r*m ∧
    (tMove w d η t x).coeff (n-r*m) = 0 ∧
    (0 < r → (tMove w d η t x).coeff (n+r*m) = (-1:ℂ)^d * (factor m d r η)⁻¹) := by
  obtain ⟨ha,hb,hc⟩ := tdata hm hk hr x d η
  have he : (rightMap w x.2.2).degree < n+r*m := mem_degreeLT.mp (w x.2.2).2.val.property
  have hf := small_mul_left he t
  refine ⟨(natDegree_add_le _ _).trans (max_le ha (natDegree_le_of_degree_le hf.le)),?_,?_⟩
  · rw [tMove,coeff_add,hb,zero_add]
    rcases (show n-r*m ≤ n+r*m by omega).eq_or_lt with h|h
    · rw [h];exact ((degree_lt_iff_coeff_zero _ _).mp hf) _ le_rfl
    · rw [coeff_C_mul,show (rightMap w x.2.2).coeff (n-r*m) = 0 from
        (w x.2.2).2.property h,mul_zero]
  intro h
  rw [tMove,coeff_add,hc h]
  exact add_eq_left.mpr ((degree_lt_iff_coeff_zero _ _).mp hf (n+r*m) le_rfl)

end XXZ.Step61.Chart

