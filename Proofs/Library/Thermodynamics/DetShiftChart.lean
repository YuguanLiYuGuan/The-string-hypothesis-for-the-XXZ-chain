import XXZ.PhaseFourDetShiftSimple

/-! Step 60 isotropic §3. Coordinates consist of the rational
polynomial pair and the large polynomial pair. At zero the map is
a direct product. In the first factor retain the dummy coordinate
used by PhaseFourDetRatGeneric. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step65.Det.Isotropic.Rational
open Step37.FcWronskian Step61.Chart
open Step61.Auxiliary (first full eqIndex)
variable {n m k : ℕ}

abbrev LargePoint (k : ℕ) := Index k → ℂ
abbrev Domain (n m : ℕ) := Point n m × LargePoint (n-m)

def high (z : ℂ) (x : Point n m) (y : LargePoint (n-m)) :=
  Shift.upper z (Q (n-m) y) (T (n-m) y) (aux x)

def low (c : ℂ[X]) (z : ℂ) (x : Point n m) (y : LargePoint (n-m)) :=
  Shift.lower z (first x) (p x (Q (n-m) y)) (Q (n-m) y) (aux x) c

def lowMap (c : ℂ[X]) (z : ℂ) (w : Domain n m) : Point n m := fun i =>
  if eqIndex i = 0 then Step61.Auxiliary.scalar w.1
  else (low c z w.1 w.2).coeff (eqIndex i - 1)

def highMap (z : ℂ) (w : Domain n m) : LargePoint (n-m) :=
  fun i => (high z w.1 w.2).coeff (finSumFinEquiv i).val

def equations (c : ℂ[X]) (a : ℂ) (w : ℂ × Domain n m) : Domain n m :=
  (lowMap c w.1 w.2 - (fun i => if eqIndex i = 0 then a else 0),highMap w.1 w.2)

def target (c : ℂ[X]) (a : ℂ) : Point n m := fun i =>
  if eqIndex i = 0 then a else (X*c).coeff (eqIndex i)

def rationalMap (x : Point n m) : Point n m :=
  fun i => MvPolynomial.eval x (system K i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

theorem input_family {f : E → LargePoint k} (hf : AnalyticAt ℂ f z) :
    Family (fun y => Q k (f y)) z ∧ Family (fun y => T k (f y)) z := by
  constructor
  · refine ⟨⟨k,fun y => (Q_leading _ _).2.le⟩,?_⟩
    intro i
    rcases lt_trichotomy i k with h|rfl|h
    · exact (show AnalyticAt ℂ (fun y => f y (Sum.inl ⟨i,h⟩)) z from Family.get hf _).congr
        (Filter.Eventually.of_forall fun y => (input_low k 1 (f y ∘ Sum.inl) ⟨i,h⟩).symm)
    · simp only [Q,input_top];exact analyticAt_const
    simp only [Q,fun y => input_high k 1 (f y ∘ Sum.inl) i h]
    exact analyticAt_const
  refine ⟨⟨k,fun y => natDegree_le_of_degree_le (T_degree_lt _ _).le⟩,?_⟩
  intro i
  by_cases h : i < k
  · exact (show AnalyticAt ℂ (fun y => f y (Sum.inr ⟨i,h⟩)) z from Family.get hf _).congr
      (Filter.Eventually.of_forall fun y => (input_low k 0 (f y ∘ Sum.inr) ⟨i,h⟩).symm)
  simp only [fun y => (degree_lt_iff_coeff_zero _ _).mp (T_degree_lt k (f y)) i (le_of_not_gt h)]
  exact analyticAt_const

theorem equations_analytic (hm : m ≤ n) {w : Domain n m}
    (h0 : (Q (n-m) w.2).eval 0 ≠ 0) (c : ℂ[X]) (a : ℂ) :
    AnalyticAt ℂ (equations c a) (0,w) := by
  let Z : ℂ × Domain n m := (0,w)
  have hx : AnalyticAt ℂ (fun y : ℂ × Domain n m => y.2.1) Z :=
    analyticAt_fst.comp analyticAt_snd
  have hy : AnalyticAt ℂ (fun y : ℂ × Domain n m => y.2.2) Z :=
    analyticAt_snd.comp analyticAt_snd
  obtain ⟨hV,hR⟩ := input_family hy
  have hh := Shift.family_upper analyticAt_fst hV hR (aux_family hx)
    (fun t => (aux_monic t.2.1 hm).1)
  have hl := Shift.family_lower analyticAt_fst rfl (first_family hx) (p_family hx hV h0) hV
    (aux_family hx) c
  apply AnalyticAt.prod
  · apply AnalyticAt.sub _ analyticAt_const
    apply analyticAt_pi_iff.mpr
    intro i
    simp only [lowMap]
    split
    · exact Family.mv_at hx _
    exact hl.coeff _
  exact analyticAt_pi_iff.mpr fun i => hh.coeff _

theorem center_high (hm : m ≤ n) (w : Domain n m) :
    highMap 0 w = mapCoeff (n-m) 1 w.2 := by
  funext i
  have hi : (finSumFinEquiv i).val < 2*(n-m) := by
    rw [two_mul]
    exact (finSumFinEquiv i).isLt
  rw [highMap,high,Shift.large_at_zero (aux_monic w.1 hm).2,(aux_monic w.1 hm).1,
    coeff_sub,coeff_X_pow,ite_eq_right hi.ne,sub_zero,mapCoeff,center_site]

theorem center_map (hm : m ≤ n) (c : ℂ[X]) (a : ℂ) (w : Domain n m)
    (h0 : (Q (n-m) w.2).eval 0 ≠ 0) :
    equations c a (0,w) = (rationalMap w.1 - target c a,mapCoeff (n-m) 1 w.2) := by
  refine Prod.ext ?_ (center_high hm w)
  funext i
  simp only [equations,Pi.sub_apply,lowMap,target,rationalMap,system]
  split
  · rfl
  · next hi =>
    have he : MvPolynomial.eval w.1 (Step61.Auxiliary.site 0 K i) =
        (full 0 K w.1).coeff (eqIndex i) :=
      (Step61.Auxiliary.full_coeff _ _ (by simp) (fun i j => (head i j).1) _ _).symm
    rw [low,limiting _ _ _ h0,he,Shift.full_eq,coeff_sub,sub_zero]
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hj,coeff_X_mul,coeff_X_mul,show j.succ-1 = j by omega,P₀]

theorem affine_line {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (b v : B) :
    HasDerivAt (fun t : ℂ => b + t • v) v 0 := by
  simpa using! (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add b)

theorem center_deriv (hm : m ≤ n) (c : ℂ[X]) (a : ℂ) (w : Domain n m)
    (h0 : (Q (n-m) w.2).eval 0 ≠ 0) (v : Domain n m) :
    HasDerivAt (fun t : ℂ => equations c a (0,w+t • v))
      (fderiv ℂ rationalMap w.1 v.1,fderiv ℂ (mapCoeff (n-m) 1) w.2 v.2) 0 := by
  have hf : AnalyticAt ℂ rationalMap w.1 := Family.mv_map analyticAt_id _
  have h1 := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (affine_line w.1 v.1) (by simp)
  have h2 := (differentiable_mapCoeff (n-m) 1 w.2).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (affine_line w.2 v.2) (by simp)
  apply ((h1.sub_const (target c a)).prodMk h2).congr_of_eventuallyEq
  have he := (input_family (show AnalyticAt ℂ (fun t : ℂ => w.2+t • v.2) 0 by fun_prop)).1
  have hx : (Q (n-m) (w.2+(0:ℂ) • v.2)).eval 0 ≠ 0 := by simpa using h0
  filter_upwards [(he.value (a:=fun _ => 0) analyticAt_const).continuousAt.eventually_ne hx] with t ht
  exact center_map hm c a (w+t • v) ht

theorem solve (hm : m ≤ n) (c : ℂ[X]) (w : Domain n m)
    (hx : full 0 K w.1 = X*c) (hs : Simple w.1)
    (hL : Large.Solution (n-m) (Q (n-m) w.2) (T (n-m) w.2)) :
    ∃ f : ℂ → Domain n m, AnalyticAt ℂ f 0 ∧ f 0 = w ∧
      ∀ᶠ z in 𝓝 (0:ℂ), equations c (Step61.Auxiliary.scalar w.1) (z,f z) = 0 := by
  apply local_implicit (equations_analytic hm hL.constant _ _)
  · rw [center_map hm c _ w hL.constant]
    apply Prod.ext
    · change rationalMap w.1 - target c _ = 0
      apply sub_eq_zero.mpr
      funext i
      rw [rationalMap,target,system]
      split
      · rfl
      · exact ((Step61.Auxiliary.full_coeff 0 K (by simp) (fun i j => (head i j).1)
          w.1 (eqIndex i)).symm.trans (by rw [hx]))
    change mapCoeff (n-m) 1 w.2 = 0
    funext i
    have hi : (finSumFinEquiv i).val < 2*(n-m) := by
      rw [two_mul]
      exact (finSumFinEquiv i).isLt
    rw [mapCoeff,center_site,hL.equation,coeff_X_pow,ite_eq_right hi.ne,Pi.zero_apply]
  intro v hv
  have he := (center_deriv hm c _ w hL.constant v).unique hv
  refine Prod.ext ?_ ?_
  · have h1 : fderiv ℂ rationalMap w.1 v.1 = 0 := congrArg Prod.fst he
    exact hs (h1.trans (map_zero (fderiv ℂ rationalMap w.1)).symm)
  have h2 : fderiv ℂ (mapCoeff (n-m) 1) w.2 v.2 = 0 := congrArg Prod.snd he
  exact center_injective hL (h2.trans (map_zero _).symm)

end XXZ.Step65.Det.Isotropic.Rational

