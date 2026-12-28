import XXZ.Paper93BCentre
import XXZ.FcLiftedPencil
import XXZ.PhaseThreeRadiusLayer
import Mathlib.Topology.Instances.Matrix

/-!
# Complementary subsets at exceptional preimages

Frozen step 93B, §8.4. We vary only the constant term of P. This keeps f
monic of degree 2k and makes P have simple roots disjoint from the nodes
outside finitely many parameter values. At the given point we use that f
has simple roots. The ordered nodes therefore vary analytically, even
when P itself has multiple roots or a root in common with f.
-/

noncomputable section
open Finset Filter Polynomial Lagrange Matrix
open scoped Topology ComplexConjugate

namespace XXZ.Paper93B.Centre
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {P S : ℂ[X]} {z : ι → ℂ}

private def pt (P : ℂ[X]) (t : ℂ) := P - Polynomial.C t
private def linear (P S : ℂ[X]) := X * derivative S - 2 * P

private theorem centre_pt (P S : ℂ[X]) (t : ℂ) :
    centre (pt P t) S = centre P S + Polynomial.C t * linear P S + Polynomial.C (t^2) := by
  simp only [centre, pt, linear, map_sub, derivative_C, sub_zero, map_pow]
  ring

private theorem g_pt (P S : ℂ[X]) (t : ℂ) :
    g (pt P t) S = g P S + Polynomial.C t * (derivative P + X * derivative (derivative P)) := by
  simp only [g, pt, map_sub, derivative_C, sub_zero]
  ring

private theorem monic_pt (hk : 0 < k) (hp : P.IsMonicOfDegree k) (t : ℂ) :
    (pt P t).IsMonicOfDegree k := hp.sub (by simpa using hk)

omit [DecidableEq ι] in
private theorem monic_centre_pt (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k)
    (hf : centre P S = nodal univ z) (t : ℂ) :
    (centre (pt P t) S).IsMonicOfDegree (2*k) := by
  have hl : (linear P S).natDegree ≤ k := by
    refine (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans ?_)
      (natDegree_mul_le.trans ?_))
    · rw [natDegree_X]
      have hd := natDegree_derivative_le S
      omega
    · rw [natDegree_ofNat, zero_add, hp.1]
  have h : (nodal univ z).IsMonicOfDegree (2*k) :=
    ⟨by simp [natDegree_nodal, hn], nodal_monic⟩
  rw [centre_pt, hf]
  refine (h.add_right (natDegree_mul_le.trans_lt ?_)).add_right ?_
  · rw [natDegree_C, zero_add]; omega
  · rw [natDegree_C]; omega

/-- Local root of a quadratic pencil near a simple zero of F. -/
private theorem root_pencil {F : ℂ[X]} (H : ℂ[X]) {b : ℂ}
    (hb : F.eval b = 0) (hd : (derivative F).eval b ≠ 0) :
    ∃ q : ℂ → ℂ, AnalyticAt ℂ q 0 ∧ q 0 = b ∧
      ∀ᶠ t in 𝓝 (0:ℂ), (F + Polynomial.C t * H + Polynomial.C (t^2)).eval (q t) = 0 := by
  let G₁ (r : ℂ × ℂ) := F.eval r.2 + r.1 * H.eval r.2 + r.1 ^ 2
  have he (A : ℂ[X]) : AnalyticAt ℂ (fun r : ℂ × ℂ => A.eval r.2) (0,b) := by
    simpa [Polynomial.coe_aeval_eq_eval] using
      (analyticAt_snd : AnalyticAt ℂ (fun r : ℂ × ℂ => r.2) (0,b)).aeval_polynomial A
  have ha : AnalyticAt ℂ G₁ (0,b) :=
    ((he F).add (analyticAt_fst.mul (he H))).add (analyticAt_fst.pow 2)
  have hv : HasDerivAt (fun x => G₁ (0,x)) ((derivative F).eval b) b := by
    simpa [G₁] using! F.hasDerivAt b
  have heq : fderiv ℂ G₁ (0,b) (0,1) = (derivative F).eval b :=
    (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun x : ℂ => ((0:ℂ),x)) b
      ((hasDerivAt_const b (0:ℂ)).prodMk (hasDerivAt_id b))).unique hv
  obtain ⟨q, hq, h0, hr, _⟩ := XXZ.exists_analytic_implicit_simple_root ha
    (by simp [G₁, hb]) (heq ▸ hd)
  exact ⟨q, hq, h0, by simpa [G₁] using hr⟩

private theorem moving_nodes (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k)
    (hf : centre P S = nodal univ z) :
    ∃ y : ℂ → ι → ℂ, y 0 = z ∧ (∀ i, ContinuousAt (fun t => y t i) 0) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), Function.Injective (y t) ∧ (∀ i, y t i ≠ 0) ∧
        centre (pt P t) S = nodal univ (y t) := by
  choose q ha h0 hr using fun i => root_pencil (linear P S)
    (eval_nodal_at_node (v := z) (mem_univ i)) (derivative_node_ne hz i)
  let y : ℂ → ι → ℂ := fun t i => q i t
  have he : y 0 = z := funext h0
  have hc (i) : ContinuousAt (fun t => y t i) 0 := (ha i).continuousAt
  have hne (i j : ι) : ∀ᶠ t in 𝓝 (0:ℂ), i ≠ j → y t i ≠ y t j := by
    by_cases h : i = j
    · exact .of_forall fun _ hij => (hij h).elim
    have hdiff : y 0 i - y 0 j ≠ 0 := by rw [he]; exact sub_ne_zero.mpr (hz.ne h)
    exact (((hc i).sub (hc j)).eventually_ne hdiff).mono fun _ hh _ => sub_ne_zero.mp hh
  have hzero : ∀ᶠ t in 𝓝 (0:ℂ), ∀ i, y t i ≠ 0 :=
    eventually_all.mpr fun i => (hc i).eventually_ne (by rw [he]; exact hz0 i)
  refine ⟨y, he, hc, ?_⟩
  filter_upwards [hzero, eventually_all.mpr hr,
    eventually_all.mpr fun i => eventually_all.mpr (hne i)] with t ht hrt hpair
  have hi : Function.Injective (y t) := fun i j hij => by_contra fun h => hpair i j h hij
  have hm := monic_centre_pt hn hk hp hs hf t
  refine ⟨hi, ht, ?_⟩
  apply Polynomial.eq_of_degree_le_of_eval_index_eq univ hi.injOn
  · rw [degree_eq_natDegree hm.ne_zero, hm.1, card_univ, hn]
  · rw [degree_eq_natDegree hm.ne_zero, hm.1, degree_nodal, card_univ, hn]
  · rw [hm.2.leadingCoeff, nodal_monic.leadingCoeff]
  · intro i _
    rw [centre_pt, hf, eval_nodal_at_node (mem_univ i)]
    exact hrt i

private theorem has_S (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hf : centre P S = nodal univ z) :
    S ≠ 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  intro hs
  have he : P^2 = nodal univ z := by simpa [centre, hs] using hf
  have h0 := eval_nodal_at_node (v := z) (mem_univ i)
  rw [← he, eval_pow] at h0
  have hp : P.eval (z i) = 0 := by_contra fun h => (pow_ne_zero 2 h) h0
  apply derivative_node_ne hz i
  rw [← he, pow_two, derivative_mul]
  simp [hp]

private theorem avoid_roots (P : ℂ[X]) {D : ℂ[X]} (hd : D ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ a, (pt P t).eval a = 0 → D.eval a ≠ 0 := by
  classical
  have h : ∀ᶠ t in cofinite, t ∉ (D.roots.toFinset.image P.eval : Finset ℂ) := by
    exact (D.roots.toFinset.image P.eval).eventually_cofinite_notMem
  filter_upwards [(nhdsNE_le_cofinite (0:ℂ)) h] with t ht
  intro a ha he
  rw [pt, eval_sub, eval_C, sub_eq_zero] at ha
  exact ht (mem_image.mpr ⟨a, Multiset.mem_toFinset.mpr ((mem_roots hd).mpr he), ha⟩)

private theorem roots_nodal {Q : ℂ[X]} (hq : Q.IsMonicOfDegree k)
    (hder : ∀ a, Q.eval a = 0 → (derivative Q).eval a ≠ 0) :
    ∃ x : Fin k → ℂ, Function.Injective x ∧ Q = nodal univ x := by
  obtain ⟨x, hx⟩ := XXZ.Arithmetic.Exterior.enumerate_roots hq.1
  have he : Q = nodal univ x := by
    rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic hq.2, ← hx]
    simp only [nodal_eq, Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def]
  refine ⟨x, ?_, he⟩
  rw [he] at hder
  intro i j hij
  by_contra h
  apply hder _ (eval_nodal_at_node (mem_univ i))
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), hij]
  exact eval_nodal_at_node (mem_erase.mpr ⟨Ne.symm h, mem_univ j⟩)

private theorem complement_regular (hc : CauchyNonzero)
    (hn : Fintype.card ι = 2*k) (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : P.IsMonicOfDegree k) (hf : centre P S = nodal univ z)
    (hd : ∀ a, P.eval a = 0 → (derivative P).eval a ≠ 0)
    (hs : ∀ a, P.eval a = 0 → S.eval a ≠ 0) (I : Finset ι) (hI : I.card = k) :
    B z (nodeValues z P S) Iᶜ = P.eval 0 * B z (nodeValues z P S) I / L z I := by
  obtain ⟨x,hx,he⟩ := roots_nodal hp hd
  have hne : ∀ i a, z i - x a ≠ 0 := by
    intro i a h
    have h0 : P.eval (z i) = 0 := by
      rw [he, sub_eq_zero.mp h]; exact eval_nodal_at_node (mem_univ a)
    have H := eval_nodal_at_node (v := z) (mem_univ i)
    rw [← hf] at H
    simp only [centre, eval_add, eval_pow, h0, zero_pow (by decide : 2 ≠ 0), eval_mul, eval_X,
      eval_sub, zero_mul, sub_zero, zero_add] at H
    exact mul_ne_zero (hz0 i) (mul_ne_zero (hd _ h0) (hs _ h0)) H
  rw [he] at hf ⊢
  exact complement_nodal hc hn hz hz0 hx hne hf I hI

variable {y w : ℂ → ι → ℂ}

omit [Fintype ι] in
private theorem continuous_r (hy : ∀ i, ContinuousAt (fun t => y t i) 0)
    (hi : Function.Injective (y 0)) (i j : ι) :
    ContinuousAt (fun t => r (y t) i j) 0 := by
  by_cases he : i = j
  · simp [r, he, continuousAt_const]
  exact (hy i).mul (((hy i).sub (hy j)).inv₀ (sub_ne_zero.mpr (hi.ne he)))

private theorem continuous_A (hy : ∀ i, ContinuousAt (fun t => y t i) 0)
    (hi : Function.Injective (y 0)) (hw : ∀ i, ContinuousAt (fun t => w t i) 0) :
    ContinuousAt (fun t => A (y t) (w t)) 0 := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  simp only [A, Matrix.add_apply, diagonal_apply, Matrix.of_apply]
  refine ContinuousAt.add ?_ (continuous_r hy hi i j)
  by_cases h : i = j
  · simp only [h, ite_true]
    exact (hw j).sub (tendsto_finsetSum univ fun a _ => continuous_r hy hi j a)
  · simpa only [ite_eq_right h] using (continuousAt_const :
        ContinuousAt (fun _ : ℂ => (0:ℂ)) 0)

omit [Fintype ι] in
private theorem continuous_B (hy : ∀ i, ContinuousAt (fun t => y t i) 0)
    (hi : Function.Injective (y 0)) (hw : ∀ i, ContinuousAt (fun t => w t i) 0)
    (I : Finset ι) : ContinuousAt (fun t => B (y t) (w t) I) 0 := by
  have h := continuous_A (y := fun t (i : I) => y t i) (w := fun t (i : I) => w t i)
    (fun i => hy i) (hi.comp Subtype.val_injective) (fun i => hw i)
  exact (continuous_id.matrix_det :
    Continuous (Matrix.det : Matrix I I ℂ → ℂ)).continuousAt.comp h

private theorem continuous_values (P S : ℂ[X]) (hy : ∀ i, ContinuousAt (fun t => y t i) 0)
    (hi : Function.Injective (y 0)) (i : ι) :
    ContinuousAt (fun t => nodeValues (y t) (pt P t) S i) 0 := by
  have he (A : ℂ[X]) : ContinuousAt (fun t => A.eval (y t i)) 0 :=
    A.continuous.continuousAt.comp (hy i)
  have hn : ContinuousAt (fun t => (g (pt P t) S).eval (y t i)) 0 := by
    simp only [g_pt, eval_add, eval_mul, eval_C]
    exact (he (g P S)).add (continuousAt_id.mul ((he (derivative P)).add
      ((he X).mul (he (derivative (derivative P))))))
  have hd : ContinuousAt (fun t => (derivative (nodal univ (y t))).eval (y t i)) 0 := by
    simp only [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal]
    exact tendsto_finsetProd _ fun j _ => (hy i).sub (hy j)
  exact hn.div hd (derivative_node_ne hi i)

set_option maxHeartbeats 650000 in
/-- Complementary relation of Lemma 8.4, including repeated roots of P
    and common roots of P and the centre polynomial. -/
theorem complement (hc : CauchyNonzero)
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k)
    (hf : centre P S = nodal univ z) (I : Finset ι) (hI : I.card = k) :
    B z (nodeValues z P S) Iᶜ = P.eval 0 * B z (nodeValues z P S) I / L z I := by
  obtain ⟨y,hy,hct,hm⟩ := moving_nodes hn hk hz hz0 hp hs hf
  have hi : Function.Injective (y 0) := by rw [hy]; exact hz
  have hD : derivative P ≠ 0 := fun h => hk.ne' (hp.1.symm.trans (Polynomial.derivative_eq_zero.mp h))
  let w : ℂ → ι → ℂ := fun t => nodeValues (y t) (pt P t) S
  have hw : ∀ i, ContinuousAt (fun t => w t i) 0 := continuous_values P S hct hi
  have hl : ContinuousAt (fun t => L (y t) I) 0 := tendsto_finsetProd I fun i _ => hct i
  have hl0 : L (y 0) I ≠ 0 := by rw [hy]; exact prod_ne_zero_iff.mpr fun i _ => hz0 i
  have hp0 : ContinuousAt (fun t => (pt P t).eval 0) 0 := by
    simp only [pt, eval_sub, eval_C]; exact continuousAt_const.sub continuousAt_id
  have he : (fun t => B (y t) (w t) Iᶜ) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun t => (pt P t).eval 0 * B (y t) (w t) I / L (y t) I) := by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds, avoid_roots P hD,
      avoid_roots P (has_S hn hk hz hf)] with t ht hd hs'
    have hd' : ∀ a, (pt P t).eval a = 0 → (derivative (pt P t)).eval a ≠ 0 := by
      simpa only [pt, map_sub, derivative_C, sub_zero] using hd
    exact complement_regular hc hn ht.1 ht.2.1 (monic_pt hk hp t) ht.2.2 hd' hs' I hI
  have hlim : B (y 0) (w 0) Iᶜ = (pt P 0).eval 0 * B (y 0) (w 0) I / L (y 0) I :=
    tendsto_nhds_unique_of_eventuallyEq
      ((continuous_B hct hi hw Iᶜ).tendsto.mono_left nhdsWithin_le_nhds)
      (((hp0.mul (continuous_B hct hi hw I)).div hl hl0).tendsto.mono_left nhdsWithin_le_nhds) he
  have hpz : pt P 0 = P := by simp [pt]
  have hwz : w 0 = nodeValues z P S := by rw [show w 0 = nodeValues (y 0) (pt P 0) S from rfl, hy, hpz]
  rw [hy, hwz, hpz] at hlim
  exact hlim

/-- Lemma 8.4 for all centre preimages. The external Cauchy theorem
    is the only input besides the conditions on k, P, S and the nodes. -/
theorem squares {l : ι → ℝ} (hc : CauchyNonzero)
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0)
    (hz : Function.Injective l)
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k)
    (hf : centre P S = nodal univ (fun i => (l i : ℂ))) :
    let z : ι → ℂ := fun i => l i
    let u := nodeValues z P S
    let J := (LinearMap.toMatrix' (fderiv ℂ (G z) u).toLinearMap).det
    (∑ I ∈ subsets ι k, B z u I / L z I) = k.factorial / P.eval 0 ∧
    ‖J‖ = ‖P.eval 0‖ * (∑ I ∈ subsets ι k, ‖B z u I‖ ^ 2 / ‖L z I‖) ∧
    Real.sqrt ‖(nodal univ z).eval 0‖ * (k.factorial : ℝ) ^ 2 / (∑ I ∈ subsets ι k, ‖L z I‖) ≤ ‖J‖ := by
  let z : ι → ℂ := fun i => l i
  have hz0 : ∀ i, z i ≠ 0 := by
    intro i
    change (l i : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (hl.elim (fun h => (h i).ne') (fun h => (h i).ne))
  have hzr : ∀ i, conj (z i) = z i := by simp [z]
  have hi : Function.Injective z := fun _ _ he => hz (Complex.ofReal_injective he)
  have h := complement hc hn hk hi hz0 hp hs hf
  refine ⟨sum_div_L hn (constant_ne_zero hz0 hf) h (sum_B_factorial hn hk hi hz0 hp hs hf), ?_⟩
  have hsq := squares_of_complement hn hk hi hz0 hzr (real_sign hl) hp hs hf h
  rw [hf] at hsq
  exact hsq

/-- The nonempty set of ordered pairs of distinct nodes in Lemma 7.4. -/
theorem node_pairs (hn : Fintype.card ι = 2*k) (hk : 0 < k) :
    (univ : Finset ι).offDiag.Nonempty := by
  haveI : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,j,h⟩ := exists_pair_ne ι
  exact ⟨(i,j), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, h⟩⟩

/-- The maximum over i ≠ j, with the complex nodes held fixed. -/
def Ystar (z : ι → ℂ) (hn : Fintype.card ι = 2*k) (hk : 0 < k) : ℝ :=
  univ.offDiag.sup' (node_pairs hn hk) fun ij => ‖z ij.1 / (z ij.1 - z ij.2)‖

theorem Ystar_upper (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (z : ι → ℂ) (i j : ι) (h : i ≠ j) : ‖r z i j‖ ≤ Ystar z hn hk := by
  have he : (i,j) ∈ (univ : Finset ι).offDiag := mem_offDiag.mpr ⟨mem_univ _, mem_univ _, h⟩
  simpa only [r, div_eq_mul_inv, Ystar] using
    (Finset.le_sup' (fun ij : ι × ι => ‖z ij.1 / (z ij.1 - z ij.2)‖) he)

/-- Lemma 7.4, with its precise maximum and coefficient degree assumptions. -/
theorem upper (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z)
    (hp : P.IsMonicOfDegree k) (hs : S.degree < k)
    (hf : centre P S = nodal univ z) :
    ‖(LinearMap.toMatrix' (fderiv ℂ (G z) (nodeValues z P S)).toLinearMap).det‖ ≤
      (12 * (k : ℝ) * (1 + Ystar z hn hk)) ^ (2*k) := by
  have hS : S.natDegree ≤ k := by
    by_cases h : S = 0
    · simp [h]
    exact ((natDegree_lt_iff_degree_lt h).mpr hs).le
  obtain ⟨⟨i,j⟩,h⟩ := node_pairs hn hk
  have hy := (norm_nonneg _).trans (Ystar_upper hn hk z i j (mem_offDiag.mp h).2.2)
  exact preimage_upper hn hz hp.1.le hS hf hy (Ystar_upper hn hk z)

/-- Perturb the constant coefficient of P. For distinct nonzero nodes of
    the output, its ordered roots and the quadratic Jacobian vary continuously.
    Away from zero in a small disk the input has simple roots, all disjoint
    from the nodes. This is the same perturbation as in lemma 8.4. -/
theorem regular_nearby_nodes (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hp : P.IsMonicOfDegree k) (hs : S.natDegree ≤ k)
    (hf : centre P S = nodal univ z) :
    ∃ y : ℂ → ι → ℂ, y 0 = z ∧ (∀ i, ContinuousAt (fun t => y t i) 0) ∧
      ContinuousAt (fun t => let w := nodeValues (y t) (P - Polynomial.C t) S; (M (y t) w w).det) 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), Function.Injective (y t) ∧ (∀ i, y t i ≠ 0) ∧
        centre (P - Polynomial.C t) S = nodal univ (y t) ∧
        ∃ x : Fin k → ℂ, Function.Injective x ∧ (∀ i a, y t i - x a ≠ 0) ∧
          P - Polynomial.C t = nodal univ x := by
  obtain ⟨y,hy,hct,hm⟩ := moving_nodes hn hk hz hz0 hp hs hf
  have hi : Function.Injective (y 0) := by rw [hy]; exact hz
  have hD : derivative P ≠ 0 := fun h => hk.ne' (hp.1.symm.trans (Polynomial.derivative_eq_zero.mp h))
  let w : ℂ → ι → ℂ := fun t => nodeValues (y t) (pt P t) S
  have hw : ∀ i, ContinuousAt (fun t => w t i) 0 := continuous_values P S hct hi
  refine ⟨y,hy,hct,?_,?_⟩
  · have h := continuous_A (w := fun t => w t + w t) hct hi (fun i => (hw i).add (hw i))
    exact (continuous_id.matrix_det :
      Continuous (Matrix.det : Matrix ι ι ℂ → ℂ)).continuousAt.comp h
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds, avoid_roots P hD,
    avoid_roots P (has_S hn hk hz hf)] with t ht hder hS
  obtain ⟨hy',hy0,hf'⟩ := ht
  refine ⟨hy',hy0,hf',?_⟩
  have hd : ∀ a, (pt P t).eval a = 0 → (derivative (pt P t)).eval a ≠ 0 := by
    simpa only [pt, map_sub, derivative_C, sub_zero] using hder
  obtain ⟨x,hx,he⟩ := roots_nodal (monic_pt hk hp t) hd
  refine ⟨x,hx,?_,he⟩
  intro i a h
  have h0 : (pt P t).eval (y t i) = 0 := by
    rw [he, sub_eq_zero.mp h]; exact eval_nodal_at_node (mem_univ a)
  have H := eval_nodal_at_node (v := y t) (mem_univ i)
  rw [← hf'] at H
  simp only [centre, eval_add, eval_pow, h0, zero_pow (by decide : 2 ≠ 0), eval_mul, eval_X,
    eval_sub, zero_mul, sub_zero, zero_add] at H
  exact mul_ne_zero (hy0 i) (mul_ne_zero (hd _ h0) (hS _ h0)) H

end XXZ.Paper93B.Centre
end
