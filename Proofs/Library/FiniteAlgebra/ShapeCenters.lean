import XXZ.PhaseThreeShapeSpectrum
import XXZ.FcGate

/-! Step 40 §4.1. After scaling t=qY there is a unique inverse root per
row near 1/2. At Y=2 the full matrix vanishes at q=0, so that distance
is O(q) by the spectral radius bound. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

open Step33 Step37 Matrix Polynomial Step61.Fixed.Comparison
open scoped Matrix.Norms.Operator

namespace Roots
variable {n H : ℕ} (r : Roots n H)

theorem far_cases (hn : 2 ≤ n) (w : Word n) (j : Fin (r.b w)) :
    r.z₀ w j = 0 ∨ r.z₀ w j = 1/2 := by
  by_cases hz : r.z₀ w j = 0
  · exact .inl hz
  obtain ⟨s,hs⟩ := r.limiting_value hn w (r.z₀ w j)⁻¹
  have he : r.rest w (r.z₀ w j)⁻¹ = 0 := by
    unfold rest
    rw [prod_eq_zero (mem_univ j) (by rw [mul_inv_cancel₀ hz,sub_self]),mul_zero]
  have ha : 1-(r.z₀ w j)⁻¹ ≠ 0 := sub_ne_zero.mpr fun h =>
    r.z_ne w j (inv_eq_one.mp h.symm)
  rw [he,zero_mul] at hs
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp hs.symm).resolve_right (pow_ne_zero _ ha))
  right
  rw [one_div,hb,inv_inv]

theorem middle (hn : 2 ≤ n) (w : Word n) : ∃! j, r.z₀ w j = 1/2 := by
  obtain ⟨s,hs⟩ := r.limiting_value hn w 2
  have hnz : 1-(2:ℂ) ≠ 0 := by norm_num
  rw [sub_self,zero_mul,rest] at hs
  obtain ⟨j,_,hj⟩ := prod_eq_zero_iff.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (pow_ne_zero _ hnz))).resolve_left
      (by norm_num : (2:ℂ) ≠ 0))
  have he : r.z₀ w j = 1/2 := by linear_combination -hj / 2
  refine ⟨j,he,?_⟩
  let B (Y : ℂ) := (∏ l ∈ univ.erase j, (1-r.z₀ w l*Y)) * (1-Y)^r.a w
  have hf : ∃ v : Word n, ∃ᶠ i in atTop, B (2-r.q.q i) =
      (1-(2-r.q.q i))^domainWallCount v := by
    apply frequently_exists.mp
    apply Eventually.frequently
    filter_upwards with i
    obtain ⟨v,hv⟩ := r.limiting_value hn w (2-r.q.q i)
    refine ⟨v,mul_left_cancel₀ (r.q.ne i) ?_⟩
    rw [rest,← mul_prod_erase _ _ (mem_univ j),he,sub_sub_cancel] at hv
    unfold B
    convert hv using 1
    ring
  obtain ⟨v,hv⟩ := hf
  have ht : Tendsto (fun i => 2-r.q.q i) atTop (𝓝 2) := by simpa using r.q.limit.const_sub 2
  have hc : Continuous B := by unfold B; fun_prop
  have hb := tendsto_nhds_unique_of_frequently_eq ((hc.tendsto 2).comp ht)
    ((ht.const_sub 1).pow (domainWallCount v)) hv
  intro k hk
  by_contra h
  have h0 : B 2 = 0 := by
    unfold B
    rw [prod_eq_zero (mem_erase.mpr ⟨h,mem_univ k⟩) (by rw [hk]; norm_num),zero_mul]
  exact (pow_ne_zero _ hnz) (hb.symm.trans h0)

theorem scalar_bound_two (hn : 2 ≤ n) (w : Word n) :
    Bound r.q (fun i => scalar (r.τ i) w (r.q.q i * 2)) 1 := by
  have ht (a b : Word n) : X ∣ pencil n 2 a b := by
    have h := congrFun (congrFun (pencil_zero hn 2) a) b
    rw [Matrix.map_apply,coe_evalRingHom] at h
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,h]
    simp
  choose P hP using ht
  let A (z : ℂ) := Matrix.of fun a b => (P a b).eval z
  have ha (i : ℕ) : scalar (r.τ i) w (r.q.q i * 2) ∈
      spectrum ℂ (r.q.q i • A (r.q.q i)) := by
    have he : r.q.q i • A (r.q.q i) = (pencil n 2).map (evalRingHom (r.q.q i)) := by
      ext a b
      rw [Matrix.map_apply,coe_evalRingHom,hP,eval_mul,eval_X]
      rfl
    rw [he,pencil_eval n 2 _ (r.q.ne i)]
    obtain ⟨v,hv⟩ := r.joint i
    apply (WallExchange.spectrum_mulVec_iff _ _).mpr
    refine ⟨v w,v.ne_zero w,?_⟩
    simp only [← opC_sum,sum_mulVec,smul_mulVec,hv,smul_smul,← Finset.sum_smul,scalar]
  have hc : Continuous A := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (P i j).continuous
  have hl := ((hc.tendsto 0).comp r.q.limit).norm.mul_const ‖(1 : Sq n ℂ)‖
  apply Asymptotics.IsBigO.of_bound (‖A 0‖ * ‖(1 : Sq n ℂ)‖ + 1)
  filter_upwards [hl.eventually_le_const (lt_add_one _)] with i hi
  refine (spectrum.norm_le_norm_mul_of_mem (ha i)).trans ?_
  rw [norm_smul,mul_assoc,mul_comm,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

theorem middle_bound (hn : 2 ≤ n) (w : Word n) (j : Fin (r.b w)) (hj : r.z₀ w j = 1/2) :
    Bound r.q (fun i => r.z w j i - 1/2) 1 := by
  let f (i : ℕ) := (-4:ℂ) * (∏ k ∈ univ.erase j, (1-r.z w k i * 2)) *
    ∏ k, (1-r.y w k i * 2)
  have hl := tendsto_finsetProd (univ.erase j)
    (fun k _ => ((r.z_lim w k).mul_const 2).const_sub 1)
  have hr := tendsto_finsetProd (univ : Finset (Fin (r.a w)))
    (fun k _ => ((r.y_lim w k).mul_const 2).const_sub 1)
  have ht := (hl.const_mul (-4)).mul hr
  have hnz : (-4:ℂ) * (∏ k ∈ univ.erase j, (1-r.z₀ w k * 2)) *
      (∏ _k : Fin (r.a w), (1-1*2)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num)
      (prod_ne_zero_iff.mpr fun k hk => ?_)) (prod_ne_zero_iff.mpr fun _ _ => by norm_num)
    have he : r.z₀ w k = 0 := (r.far_cases hn w k).resolve_right fun he =>
      (mem_erase.mp hk).1 ((r.middle hn w).unique he hj)
    simp [he]
  have hf := (Scaled.zero r.q (ht.inv₀ hnz)).bound.bounded_mul (r.scalar_bound_two hn w)
  apply hf.congr
  filter_upwards [ht.eventually_ne hnz] with i hi
  change (f i)⁻¹ * scalar (r.τ i) w (r.q.q i * 2) = _
  change f i ≠ 0 at hi
  apply mul_left_cancel₀ hi
  rw [← mul_assoc,mul_inv_cancel₀ hi,one_mul,r.factor,← mul_prod_erase _ _ (mem_univ j)]
  unfold f
  ring

end Roots
end XXZ.Step42.Shape

/-! Step 40 §4.1, upper bound in (2). At large c multiply every gate
by r=1/c. The equal diagonal, unequal diagonal and swap weights become
r, 1, rt. Each exchange can remove at most one future equal edge. -/
namespace XXZ.Step42.Shape

open Step33 Step37 WallMatch
variable {L m : ℕ} {R : Type*} [CommRing R]

private theorem suffix_large (r t : R) (T : Conf L)
    {k : ℕ} (e : Fin k → Fin L) (start : Fin (L+1))
    (he : ∀ i, (e i).val = start.val + i.val)
    (S : Conf L) (a b : Bool) (x : Fin k → Bool)
    (hl : spins _ S start = (a != b)) (hr : ∀ i, spins _ S (e i).succ = x i)
    (d : ℕ) (hd : d ≤ k - (marks a (List.ofFn x)).count true - (if b then 1 else 0)) :
    r^d ∣ (List.ofFn (fun i => gate r (r*t) 1 (e i))).prod S T := by
  induction k generalizing start S a b d with
  | zero =>
    have hz : d = 0 := by omega
    simp [hz]
  | succ k ih =>
    have hj : (e 0).castSucc = start := Fin.ext (by simp [he])
    obtain ⟨ha,hb⟩ := toggle start (e 0) hj S a b (x 0) hl (hr 0)
    rw [List.ofFn_succ,marks] at hd
    rw [List.ofFn_succ,List.prod_cons,Matrix.mul_apply]
    apply Finset.dvd_sum
    intro U _
    have hs : gate r (r*t) 1 (e 0) S U = gate r (r*t) 1 (e 0) U S :=
      congrFun (congrFun (gate_transpose r (r*t) 1 (e 0)) U) S
    rw [hs,tr_gate_apply]
    let y := fun i : Fin k => x i.succ
    let f := fun i : Fin k => e i.succ
    have he' (i : Fin k) : (f i).val = (e 0).succ.val + i.val := by
      simp [f,he]
      omega
    have step (z : Bool) (w : ℕ) (v : R) (hv : r^w ∣ v)
        (h₀ : spins _ U (e 0).succ = (x 0 != z))
        (h₁ : ∀ i, spins _ U (f i).succ = y i)
        (h₂ : d-w ≤ k - (marks (x 0) (List.ofFn y)).count true - (if z then 1 else 0)) :
        r^d ∣ v * (List.ofFn (fun i => gate r (r*t) 1 (f i))).prod U T := by
      have aux : r^(d-w) ∣ (List.ofFn (fun i => gate r (r*t) 1 (f i))).prod U T := by
        exact ih f (e 0).succ he' U (x 0) z y h₀ h₁ (d-w) h₂
      exact (pow_dvd_pow r (show d ≤ w+(d-w) by omega)).trans
        (by rw [pow_add]; exact mul_dvd_mul hv aux)
    by_cases hU : U = S
    · subst U
      rw [ite_eq_left rfl]
      by_cases hp : (a != x 0) = b
      · rw [ite_eq_left (ha.mpr hp)]
        apply step false 1 r (by simp) (by simp [hr]) (fun i => hr i.succ)
        rw [hp] at hd
        cases b <;> simp [y] at hd ⊢ <;> omega
      have hn : (a != x 0) = !b := eq_not_bool hp
      rw [ite_eq_right (mt ha.mp hp)]
      apply step false 0 1 (by simp) (by simp [hr]) (fun i => hr i.succ)
      rw [hn] at hd
      cases b <;> simp [y] at hd ⊢ <;> omega
    rw [ite_eq_right hU]
    by_cases hf : U = bondFlip (e 0) S
    · rw [ite_eq_left hf]
      subst U
      have hp : (a != x 0) ≠ b := fun eq => hU ((bondFlip_eq_self _ _).mpr (ha.mpr eq))
      have hn : (a != x 0) = !b := eq_not_bool hp
      apply step true 1 (r*t) (by simp) (hb hp) (fun i => (farther e start he S i).trans (hr i.succ))
      rw [hn] at hd
      cases b <;> simp [y] at hd ⊢ <;> omega
    simp [hf]

def equalCount (s : Sector L m) := L - 1 - domainWallCount s

private theorem row_large (r t : R)
    (s : Sector L m) (S T : Conf L) (hs : ∀ i : Fin L, i.succ ∈ S ↔ i ∈ s.val) :
    r ^ equalCount s ∣ row r (r*t) 1 S T := by
  refine suffix_large r t T (fun i => i) 0 (by simp) S (spins _ S 0) false
    (spins L s.val) (by simp) (fun i => by simp [spins,hs]) _ ?_
  cases L with
  | zero => simp [equalCount]
  | succ n =>
    have he : marks (spins _ S 0) (List.ofFn (spins _ s.val)) =
        (spins _ S 0 != spins _ s.val 0) :: walls (List.ofFn (spins _ s.val)) := by
      rw [List.ofFn_succ,marks,walls]
    rw [he,List.count_cons,walls_eq_domain]
    simp only [equalCount,Bool.false_eq_true,ite_false]
    split <;> omega

private theorem transfer_large (r t : R) (s s' : Sector L m) :
    r ^ (equalCount s + equalCount s') ∣ transfer r (r*t) 1 s s' := by
  have hd (S T : Conf L) (hs : ∀ i : Fin L, i.succ ∈ S ↔ i ∈ s.val)
      (ht' : ∀ i : Fin L, i.succ ∈ T ↔ i ∈ s'.val) :
      r ^ (equalCount s + equalCount s') ∣ doubleRow r (r*t) 1 S T := by
    rw [doubleRow,Matrix.mul_apply,pow_add]
    apply Finset.dvd_sum
    intro U _
    exact mul_dvd_mul (row_large r t s S U hs) (row_large r t s' T U ht')
  rw [tr_transfer_apply]
  exact dvd_add (hd _ _ (tr_succ_mem_lift s) (tr_succ_mem_lift s'))
    (hd _ _ (by simp [tr_succ_mem_lift]) (by simp [tr_succ_mem_lift]))

private theorem det_large (L m : ℕ) (r t : R) :
    r ^ (2 * ∑ s : Sector L m, equalCount s) ∣ (transfer (L := L) (M := m) r (r*t) 1).det := by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  have he : 2 * ∑ s : Sector L m, equalCount s =
      ∑ s, (equalCount (σ s) + equalCount s) := by
    rw [sum_add_distrib,Equiv.sum_comp σ (equalCount),two_mul]
  rw [he,← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun s _ => transfer_large r t _ _

open Polynomial

private theorem scale (L m : ℕ) (r t : ℂ) (hr : r ≠ 0) :
    (transfer (L := L) (M := m) r (r*t) 1) =
      r^(2*L) • transfer 1 t r⁻¹ := by
  rw [← transfer_scale,mul_one,mul_inv_cancel₀ hr]

private theorem det_large_zero (n : ℕ) (hn : 2 ≤ n) (r : ℂ) (hr : r ≠ 0) :
    (transfer (L := 2*n) (M := n) r (r*0) 1).det =
      r ^ (2 * ∑ s : Word n, equalCount s) * (1+r^2)^Fintype.card (Word n) := by
  rw [scale _ _ r _ hr,transfer_zero n (by omega),Matrix.det_smul,Matrix.det_diagonal,
    Finset.mul_sum,← prod_pow_eq_pow_sum,← card_univ,← prod_const,← prod_const,
    ← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  have hw : domainWallCount s ≤ 2*n-1 := by
    change (∑ j : Fin (2*n-1), if (fo_l j ∈ s.val ↔ fo_r j ∈ s.val) then 0 else 1) ≤ _
    exact (sum_le_sum (g := fun _ => 1) (fun _ _ => by split <;> omega)).trans (by simp)
  have he : 2*(2*n) = 2*equalCount s + 2 + 2*domainWallCount s := by
    unfold equalCount; omega
  rw [he,pow_add,pow_add,← pow_mul,inv_pow r (2*domainWallCount s),inv_pow r 2]
  field_simp
  ring

theorem normalized_det (n : ℕ) (hn : 2 ≤ n) (q : Sequence) :
    ∃ P : ℂ[X][X], (P.map (evalRingHom 0)).eval 0 = 1 ∧
      ∀ r t, (transfer (L := 2*n) (M := n) r (r*t) 1).det =
        r^(2*∑ s : Word n, equalCount s) * (P.map (evalRingHom r)).eval t := by
  obtain ⟨P,hP⟩ := det_large (2*n) n (C (X : ℂ[X])) X
  have he (r t : ℂ) : (transfer (L := 2*n) (M := n) r (r*t) 1).det =
      r^(2*∑ s : Word n, equalCount s) * (P.map (evalRingHom r)).eval t := by
    let f := eval₂RingHom (evalRingHom r) t
    have hx : f X = t := eval₂_X _ _
    have hr : f (C X) = r := by
      change eval₂ _ _ (C X) = _
      rw [eval₂_C,coe_evalRingHom,eval_X]
    have h := congrArg f hP
    rw [RingHom.map_det,RingHom.mapMatrix_apply,transfer_map,map_mul,map_one,hr,hx,
      map_mul,map_pow,hr] at h
    rw [eval_map]
    exact h
  refine ⟨P,?_,he⟩
  have hl : Tendsto (fun i => (1+q.q i^2)^Fintype.card (Word n)) atTop (𝓝 1) := by
    simpa using ((q.limit.pow 2).const_add 1).pow (Fintype.card (Word n))
  apply tendsto_nhds_unique_of_forall (bivar_limit P q.limit tendsto_const_nhds) hl
  intro i
  apply mul_left_cancel₀ (pow_ne_zero (2*∑ s : Word n, equalCount s) (q.ne i))
  exact (he _ _).symm.trans (det_large_zero n hn _ (q.ne i))

end XXZ.Step42.Shape

/-! Along any row, the inverse roots tending to zero are O(q).
Otherwise a subsequence would give q/y → 0 and c⁻¹ → 0, contradicting
the nonzero constant term of the normalized determinant. -/
namespace XXZ.Step42.Shape

open Step33 Step37 Polynomial
variable {n H : ℕ}

private theorem extraction {q : Sequence} {y : ℕ → ℂ} (h : ¬Bound q y 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ i, y (φ i) ≠ 0) ∧
      Tendsto (fun i => q.q (φ i) / y (φ i)) atTop (𝓝 0) := by
  have he : ∀ k : ℕ, ∃ᶠ i in atTop, (k+1:ℝ) * ‖q.q i‖ < ‖y i‖ := by
    intro k
    by_contra! hh
    apply h
    apply Asymptotics.IsBigO.of_bound (k+1:ℝ)
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hh
  obtain ⟨φ,hφ,h₁⟩ := extraction_forall_of_frequently he
  have hp (i) : 0 < ‖y (φ i)‖ := lt_of_le_of_lt (by positivity) (h₁ i)
  refine ⟨φ,hφ,fun i => norm_pos_iff.mp (hp i),?_⟩
  have hl : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun i => norm_nonneg _) _ hl.inv_tendsto_atTop
  intro i
  rw [norm_div,div_le_iff₀ (hp i),Pi.inv_apply,← div_eq_inv_mul,le_div_iff₀ (by positivity : 0 < (i+1:ℝ)),
    mul_comm]
  exact (h₁ i).le

private theorem inv_scale {y : ℕ → ℂ} (hy : Tendsto y atTop (𝓝 0))
    (h : ∀ i, y i ≠ 0) (q : Sequence) (ht : Tendsto (fun i => q.q i / y i) atTop (𝓝 0)) :
    ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      u i ≠ 0 ∧ ((u i)⁻¹)^2 = 1-(q.q i+(q.q i)⁻¹)*(q.q i / y i)+(q.q i / y i)^2 := by
  let d (i : ℕ) := (y i - 1) * (1-q.q i * (q.q i / y i))
  have hd : Tendsto d atTop (𝓝 (-1)) := by
    simpa using (hy.sub_const 1).mul ((q.limit.mul ht).const_sub 1)
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (y i / d i) (by decide : 0 < 2)
  have hl : Tendsto (fun i => u i ^ 2) atTop (𝓝 0) := by
    simp_rw [hu]
    simpa using! hy.div hd (by norm_num : (-1:ℂ) ≠ 0)
  have hlim : Tendsto u atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hl.norm.eventually (gt_mem_nhds
      (show ‖(0:ℂ)‖ < ε^2 by rw [norm_zero]; positivity))] with i hi
    rw [dist_zero_right,← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le (by decide : 2≠0),
      ← norm_pow]
    exact hi
  refine ⟨u,hlim,?_⟩
  filter_upwards [hd.eventually_ne (by norm_num : (-1:ℂ) ≠ 0)] with i hi
  constructor
  · intro hz
    apply div_ne_zero (h i) hi
    rw [← hu,hz]
    simp
  rw [inv_pow,hu,inv_div]
  have hyi := h i
  have hqi := q.ne i
  unfold d
  field_simp
  ring

theorem Roots.zero_bound (r : Roots n H) (hn : 2 ≤ n) (w : Word n)
    (j : Fin (r.b w)) (hj : r.z₀ w j = 0) : Bound r.q (r.z w j) 1 := by
  by_contra hh
  obtain ⟨φ,hφ,h,ht⟩ := extraction hh
  let q := r.q.subseq hφ
  let y := r.z w j ∘ φ
  have hy : Tendsto y atTop (𝓝 0) := by
    rw [← hj]
    exact (r.z_lim w j).comp hφ.tendsto_atTop
  obtain ⟨u,hu,he⟩ := inv_scale hy h q ht
  obtain ⟨P,hP,hQ⟩ := normalized_det n hn q
  have hz := bivar_limit P hu ht
  rw [hP] at hz
  obtain ⟨i,⟨hi,hc⟩,hp⟩ := (he.and (hz.eventually_ne one_ne_zero)).exists
  apply mul_ne_zero (pow_ne_zero (2*∑ s : Word n, equalCount s) hi) hp
  change (u i)^(2*∑ s : Word n, equalCount s) *
    (P.map (evalRingHom (u i))).eval (q.q i / y i) = 0
  rw [← hQ,scale _ _ _ _ hi,Matrix.det_smul,← tr_transferPoly_ev _ _ _ hc]
  apply mul_eq_zero_of_right
  change ((transferPoly n).map (tr_ev (r.q.q (φ i)+(r.q.q (φ i))⁻¹)
    (r.q.q (φ i) / r.z w j (φ i)))).det = 0
  rw [(r.joint _).det]
  apply prod_eq_zero (mem_univ w)
  rw [div_eq_mul_inv,r.factor]
  rw [prod_eq_zero (mem_univ j) (by rw [mul_inv_cancel₀ (h i),sub_self]),mul_zero,zero_mul]

end XXZ.Step42.Shape
