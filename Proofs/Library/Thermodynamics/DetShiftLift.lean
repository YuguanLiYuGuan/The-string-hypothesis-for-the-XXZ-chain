import XXZ.PhaseFourDetShiftChart

/-! Step 60 isotropic §3. The original XXZ equations hold on the
analytic branch through each simple rational solution. -/
noncomputable section
open Polynomial Filter Complex
open scoped Topology
namespace XXZ.Step65.Det.Isotropic.Rational
open Step37.FcWronskian Step61.Chart
open Step61.Auxiliary (first full eqIndex)
variable {n m k : ℕ} {c U P V R : ℂ[X]} {z a : ℂ}

theorem monic_sub_zero (hu : U.IsMonicOfDegree k) (hv : V.IsMonicOfDegree k)
    (h : ∀ i < k, (U-V).coeff i = 0) : U-V = 0 := by
  ext i
  rw [coeff_zero]
  rcases lt_trichotomy i k with hi|rfl|hi
  · exact h _ hi
  · rw [coeff_sub,((isMonicOfDegree_iff ..).mp hu).2,
      ((isMonicOfDegree_iff ..).mp hv).2,sub_self]
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hu.1.trans_lt hi),
    coeff_eq_zero_of_natDegree_lt (hv.1.trans_lt hi),sub_self]

theorem scaled_monic (hu : U.IsMonicOfDegree k) (e : ℂ) :
    (U.scaleRoots e).IsMonicOfDegree k :=
  ⟨(natDegree_scaleRoots ..).trans hu.1,(monic_scaleRoots_iff _).mpr hu.2⟩

theorem high_zero (hm : m ≤ n) {w : Domain n m} (he : equations c a (z,w) = 0) :
    high z w.1 w.2 = 0 := by
  have h : highMap z w = 0 := congrArg Prod.snd he
  apply monic_sub_zero (Shift.A_monic _ ⟨(Q_leading _ _).2,(Q_leading _ _).1⟩
    (T_degree_lt _ _)) (scaled_monic (aux_monic _ hm) _)
  intro i hi
  rw [two_mul] at hi
  simpa only [highMap,Equiv.apply_symm_apply,Pi.zero_apply,high,Shift.upper] using
    congrFun h (finSumFinEquiv.symm ⟨i,hi⟩)

theorem low_zero (hm : m ≤ n) (hc : c.IsMonicOfDegree (2*n)) {w : Domain n m}
    (he : equations c a (z,w) = 0) : low c z w.1 w.2 = 0 := by
  let y := w.2
  let x := w.1
  have hh : lowMap c z w - (fun i => if eqIndex i = 0 then a else 0) = 0 :=
    congrArg Prod.fst he
  have hg : (Shift.G z (first x)*aux x).IsMonicOfDegree (2*n) := by
    have h := ((Shift.scaled_args z).monic_norm (first_monic x)).mul (aux_monic x hm)
    rw [show 2*m+2*(n-m) = 2*n by omega] at h
    exact h
  have hk := Shift.K_degree z hm (Q_leading _ y).2.le (p_degree x (Q _ y))
    (first_monic x).1.le
  apply monic_sub_zero (Shift.monic_add hg hk) hc
  intro i hi
  let j : Vars n m := finSumFinEquiv.symm ⟨i+1,by omega⟩
  have hj : eqIndex j = i+1 := by simp [j,eqIndex]
  have h' := congrFun hh j
  simp only [Pi.sub_apply,lowMap,hj,Nat.succ_ne_zero,ite_false,sub_zero,
    Nat.add_sub_cancel,Pi.zero_apply] at h'
  exact h'

theorem decode (hm : m ≤ n) (hu : U.IsMonicOfDegree m) (hp : P.degree < m)
    (hv : V.IsMonicOfDegree (n-m)) (hr : R.degree < n-m) (e : ℂ) :
    ∃ w : Index n → ℂ, Q n w = U.scaleRoots e * V ∧
      T n w = companion P (2*n-m+1) e * V + R*U.scaleRoots e := by
  have hs := scaled_monic hu e
  have hq := hs.mul hv
  rw [Nat.add_sub_of_le hm] at hq
  have ht : (companion P (2*n-m+1) e).degree < m := by
    rw [companion,degree_mul,degree_scaleRoots]
    exact (add_le_add_left degree_C_le _).trans_lt (by rwa [zero_add])
  have hT : (companion P (2*n-m+1) e*V + R*U.scaleRoots e).degree < n := by
    apply (degree_add_le _ _).trans_lt
    rw [degree_mul,degree_mul,degree_eq_natDegree hv.2.ne_zero,hv.1,
      degree_eq_natDegree hs.2.ne_zero,hs.1]
    exact max_lt
      ((WithBot.add_lt_add_of_lt_of_le (WithBot.natCast_ne_bot (n-m)) ht le_rfl).trans_eq
        (by rw [←Nat.cast_add,Nat.add_sub_of_le hm]))
      ((WithBot.add_lt_add_of_lt_of_le (WithBot.natCast_ne_bot m) hr le_rfl).trans_eq
        (by rw [←Nat.cast_add,Nat.sub_add_cancel hm]))
  exact ⟨_,Q_pack hq _,T_pack _ hT⟩

theorem unshift (hm : m ≤ n) (hc : c.IsMonicOfDegree (2*n))
    (hu : U.IsMonicOfDegree m) (hp : P.degree < m)
    (hlarge : Shift.upper 0 V R (X^(2*(n-m))) = 0)
    {w : Index n → ℂ} (hQ : Q n w = U.scaleRoots (0^2) * V)
    (hT : T n w = companion P (2*n-m+1) (0^2) * V + R*U.scaleRoots (0^2)) :
    site n (cosh 0) w = c.scaleRoots (0^2) := by
  have ht : P.natDegree ≤ m := natDegree_le_of_degree_le hp.le
  have he : companion P (2*n-m+1) (0^2) = 0 := by
    rw [companion,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by omega : 2*n-m+1-P.natDegree ≠ 0),
      map_zero,zero_mul]
  rw [Shift.split _ _ _ _ _ _ _ hQ hT,he]
  have hA : Shift.A 0 V R = X^(2*(n-m)) := by
    have H := Shift.large_at_zero (a:=X^(2*(n-m))) (V:=V) (R:=R) (monic_X_pow _)
    rw [hlarge,natDegree_X_pow] at H
    rw [Shift.A,cosh_zero,Shift.large_output]
    exact sub_eq_zero.mp H.symm
  rw [←Shift.A,hA,zero_pow (by decide : (2:ℕ) ≠ 0),scaleRoots_zero,hu.2.leadingCoeff,
    one_smul,hu.1,scaleRoots_zero,hc.2.leadingCoeff,one_smul,hc.1]
  have h : Shift.norm (argSum 1) (argProd 1) (X^m) = (X^m)^2 := by
    have hg := Shift.large_output (X^m) 0
    simpa [Shift.diff,Large.output] using hg
  rw [cosh_zero,h,←pow_mul,←pow_add,show 2*(n-m)+m*2 = 2*n by omega]
  simp [Shift.diff]

theorem decode_site (hm : m ≤ n) (hc : c.IsMonicOfDegree (2*n))
    {w : Domain n m} (he : equations c a (z,w) = 0) {v : Index n → ℂ}
    (hQ : Q n v = (first w.1).scaleRoots (z^2)*Q (n-m) w.2)
    (hT : T n v = companion (p w.1 (Q (n-m) w.2)) (2*n-m+1) (z^2) * Q (n-m) w.2 +
      T (n-m) w.2*(first w.1).scaleRoots (z^2)) :
    site n (cosh z) v = c.scaleRoots (z^2) := by
  have h := high_zero hm he
  by_cases hz : z = 0
  · subst z
    apply unshift hm hc (first_monic _) (p_degree _ _) _ hQ hT
    rw [Shift.large_at_zero (monic_X_pow _),natDegree_X_pow]
    unfold high at h
    rwa [Shift.large_at_zero (aux_monic w.1 hm).2,(aux_monic w.1 hm).1] at h
  exact Shift.to_site hm (first_monic _).1
    (natDegree_le_of_degree_le (p_degree _ _).le) hz
    (aux_monic w.1 hm).1 hc.1 hQ hT h (low_zero hm hc he)

theorem lifts (n : ℕ) : Lifts n := by
  intro m hm c hc x hx hs
  obtain ⟨V,R,hL⟩ := Large.exists_solution (n-m)
  let y : LargePoint (n-m) := Isotropic.pack (n-m) V R
  have hy : Q (n-m) y = V := Q_pack ⟨hL.degree,hL.monic⟩ _
  have ht : T (n-m) y = R := T_pack _ hL.bound
  have h0 : Large.Solution (n-m) (Q (n-m) y) (T (n-m) y) := by rwa [hy,ht]
  obtain ⟨f,hf,hf0,he⟩ := solve hm c (x,y) hx hs h0
  let g (z : ℂ) := (f z).1
  let v (z : ℂ) := Q (n-m) (f z).2
  let r (z : ℂ) := T (n-m) (f z).2
  have hg : AnalyticAt ℂ g 0 := analyticAt_fst.comp hf
  have hgr : Family v 0 ∧ Family r 0 := input_family (analyticAt_snd.comp hf)
  have hv0 : Large.Solution (n-m) (v 0) (r 0) := by simpa [v,r,hf0] using h0
  choose w hw using fun z => decode hm (first_monic (g z)) (p_degree (g z) (v z))
    (show (v z).IsMonicOfDegree (n-m) from ⟨(Q_leading _ _).2,(Q_leading _ _).1⟩)
    (show (r z).degree < n-m from T_degree_lt _ _) (z^2)
  refine ⟨w,fun z => first (g z),fun z => p (g z) (v z),v,r,
    first_family hg,p_family hg hgr.1 hv0.constant,hgr.1,hgr.2,
    by simp [g,hf0],hv0,?_⟩
  filter_upwards [he] with z hz
  exact ⟨first_monic _,⟨(Q_leading _ _).2,(Q_leading _ _).1⟩,
    p_degree _ _,T_degree_lt _ _,(hw z).1,(hw z).2,decode_site hm hc hz (hw z).1 (hw z).2⟩

end XXZ.Step65.Det.Isotropic.Rational

