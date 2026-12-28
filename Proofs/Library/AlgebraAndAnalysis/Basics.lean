import XXZ.PhaseThreeWeightGram
import XXZ.PhaseThreeGreedyTop
import XXZ.PhaseThreeBounds
import XXZ.PhaseFourDetShiftDerivative
import XXZ.PhaseFourPivotRoots
import XXZ.PhaseThreeChartRank
import XXZ.PhaseFourGAngleFormula
import XXZ.PhaseFourGAngleRate
import XXZ.PhaseFourGAngleTerminal

/-! 93B, Proposition 2.6. The proof of XXZ.Step37.degree_upper_half
also works for n = 1. Use the same weighted column selection without
dividing by the degree. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Paper93B
open XXZ.Step37
open Step33 Reduce Reduce.Greedy

theorem degree_upper_half_pos (n : ℕ) (hn : 1 ≤ n) :
    2 * M n ≤ (2*n).choose n * (2*n * (2*n-1)) := by
  let η := (1:ℝ)
  have hp : 0 < η := by norm_num [η]
  let x := 2*Complex.cosh (η:ℂ)
  have hd := specialized_rank_of_physical hp (paired_physical n hp)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cosh] at hd
  obtain ⟨B,hi,he⟩ := exists_inversion (2*n) n hp
  have hm : Matches n η B := he
  have R : Rules (2*n) x B :=
    ⟨hi,hm.first hp (by omega),hm.last hp,fun i hi j hj =>
      commute_shortSpan (hm.commute hp) (mem_shortSpan_forwardCoeff x B hi)
        (mem_shortSpan_forwardCoeff x B hj)⟩
  have hlo := R.lower
  rw [hm.coeff_eq hp] at hlo
  let S := good (2*n) B
  let A := fun k => (transferCoeff n k).map (eval₂RingHom (algebraMap ℚ ℂ) x)
  let y (s : ↥S) := word A (indices s.val)
  have hlin : LinearIndependent ℂ y := by
    have h := chosen_independent (2*n) B x
    unfold x at h
    rw [hm.coeff_eq hp] at h
    exact h
  have hspan : Submodule.span ℂ (Set.range y) ≤ (fcAlgebra n x).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s,rfl⟩
    suffices ∀ l, word A l ∈ fcAlgebra n x from this (indices s.val)
    intro l
    induction l with
    | nil => exact Subalgebra.one_mem _
    | cons i l ih =>
      rw [word_cons]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) ih
  have hcard : S.card = (2*n).choose n := by
    refine le_antisymm ?_ (hd.trans hlo)
    have ht := (Submodule.finrank_mono hspan).trans ((fc_specialization_le n x).trans
      (joint_finrank_le n))
    rw [finrank_span_eq_card hlin,Fintype.card_coe] at ht
    exact ht
  have ho : (orderBasis n).1 = (2*n).choose n := by
    simpa only [Fintype.card_fin,Word,sector_card] using rb_card n (fullRank_all n)
  let e : Fin (orderBasis n).1 ≃ ↥S :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hcard,ho])
  let l (j : Fin (orderBasis n).1) := indices (e j).val
  have hu := Upper.M_le_family_sum n l (eval₂RingHom (algebraMap ℚ ℂ) x)
    (hlin.comp e e.injective)
  have hw (j : Fin (orderBasis n).1) : (l j).sum = valence (e j).val := by
    have eq := List.sum_toFinset (fun i : ℕ => i) ((e j).val.sort_nodup (· ≤ ·))
    simpa [l,indices,valence] using eq.symm
  simp_rw [hw] at hu
  rw [Equiv.sum_comp e (fun s => valence s.val)] at hu
  have hg := R.valence_bound
  change 4 * ∑ s : ↥S, valence s.val ≤ S.card * _ at hg
  rw [hcard] at hg
  exact (Nat.mul_le_mul_left 2 hu).trans (by rw [← mul_assoc];exact hg)




theorem degree_bound (n : ℕ) (hn : 1 ≤ n) :
    M n ≤ (2*n).choose n * (2*n * (2*n-1)) := by
  have h := degree_upper_half_pos n hn
  omega

end XXZ.Paper93B
end

/-! 93B, §3.1, eq:Ldet and the two columns of variations in P,S.
All blocks use ascending monomials.  The right degree of the Sylvester
matrix is padded; in particular S need not have a nonzero last coefficient. -/
noncomputable section
open Polynomial Matrix
namespace XXZ.Paper93B.String
open Step60.Fusion Step61.Chart Step65.Det.Isotropic
variable {P S V W : ℂ[X]} {s k n b : ℕ}

theorem columns_det (A B : ℂ[X]) (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ b) :
    (columns (b+n) b A B).det = B.resultant A b n := by
  have e : b+n-b=n := by omega
  rw [← factor_columns (show b ≤ b+n by omega) hb (by rw [e];exact ha),
    factorMatrix,det_reindex_self]
  change B.resultant A b (b+n-b) = _
  rw [e]

theorem lambda_monic (hs : 0 < s) (p : ℕ) : (orbitLambda s p).Monic := by
  apply (orbitZ_monic hs).1.sub_of_left
  apply degree_lt_degree
  rw [natDegree_C,(orbitZ_monic hs).2]
  exact hs

def Lmat (n k s p : ℕ) (P S : ℂ[X]) : Matrix (Fin (k*s+n)) (Fin (k*s+n)) ℂ :=
  columns (k*s+n) (k*s) (C ((-1:ℂ)^p)*S.comp (orbitLambda s p)) (P.comp (orbitLambda s p))

theorem L_action (p : ℕ) (hV : V.degree < ↑(k*s:ℕ)) (hW : W.degree < n)
    (i : Fin (k*s+n)) :
    (Lmat n k s p P S *ᵥ glue (k*s+n) (k*s) V W) i =
      (C ((-1:ℂ)^p)*S.comp (orbitLambda s p)*V+P.comp (orbitLambda s p)*W).coeff i.val := by
  exact columns_apply (n:=k*s+n) (m:=k*s) (by omega) _ _ hV (by simpa using hW) i

theorem Ldet (hs : 0 < s) (p : ℕ) (hn : k*s ≤ n) (hP : P.Monic)
    (hp : P.natDegree = k) (ht : S.natDegree ≤ k) :
    (Lmat n k s p P S).det = ((-1:ℂ)^p)^(k*s)*(P.resultant S k k)^s := by
  have ha : (S.comp (orbitLambda s p)).natDegree ≤ n := by
    rw [natDegree_comp,lambda_deg]
    exact (Nat.mul_le_mul_right s ht).trans hn
  have hb : (P.comp (orbitLambda s p)).natDegree ≤ k*s := by
    rw [natDegree_comp,lambda_deg,hp]
  rw [Lmat,columns_det _ _ ((natDegree_C_mul_le ..).trans ha) hb,resultant_C_mul_right,
    Step61.Pivot.composite hP (lambda_monic hs p) hp (lambda_deg s p) hs ht hn]

theorem variation_det (p : ℕ) (hp : P.natDegree = k) (ht : S.natDegree ≤ k) :
    (columns (k+k) k (C ((-1:ℂ)^p)*S) (C (-((-1:ℂ)^p))*P)).det =
      (-1:ℂ)^k * (P.resultant S k k) := by
  rw [columns_det _ _ ((natDegree_C_mul_le ..).trans ht) ((natDegree_C_mul_le ..).trans hp.le),
    resultant_C_mul_right,resultant_C_mul_left,← mul_assoc,← mul_pow,
    mul_neg,← mul_pow,neg_one_mul,neg_neg,one_pow]

end XXZ.Paper93B.String

/-! 93B theorem 9.1 and formula intro:jump.
The Euclidean table is evaluated at its tie. Its two lengths are
in the opposite order to the positive modular inverse and complement
in theorem 9.1. This calculation concerns the function given by the
series. The convergence at rational angles is a separate assertion. -/
noncomputable section
open Set Real
namespace XXZ.Paper93B
open Step70.Angles

def slopeJump (x : ℝ) : ℝ := derivWithin G (Ioi x) x - derivWithin G (Iio x) x

theorem one_sided {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    DifferentiableWithinAt ℝ G (Iio x) x ∧ DifferentiableWithinAt ℝ G (Ioi x) x := by
  by_cases hi : Irrational x
  · have hd := (differentiableAt_G_iff hx).mpr hi
    exact ⟨hd.differentiableWithinAt,hd.differentiableWithinAt⟩
  obtain ⟨r,hr⟩ := not_not.mp hi
  have h : x * r.den = (r.num:ℝ) := by
    rw [←hr,Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
  have he : x * r.den = (r.num.natAbs:ℝ) := by
    have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
    simpa only [Nat.cast_natAbs, Int.cast_abs,abs_of_pos (mul_pos hx.1 hp)] using congrArg abs h
  obtain ⟨p,N,hq⟩ := finite_path hx r.pos he
  obtain ⟨L,R,hl,hr',-⟩ := jump_of_reaches hx hq
  exact ⟨hl.differentiableWithinAt,hr'.differentiableWithinAt⟩

theorem inv_jump {x : ℝ} {p s u v : ℕ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : x*s = p) (hr : Nat.Coprime p s)
    (hu : 0 < u) (hv : 0 < v) (h : u+v=s) (hi : p*u ≡ 1 [MOD s]) :
    slopeJump x = jump u v := by
  obtain ⟨i,j,_,hj,hij,hi',L,R,hL,hR,hf,_⟩ := jump_at_reduced hx hs he hr
  have hiu := Nat.ModEq.cancel_left_of_coprime hr.symm (hi'.trans hi.symm)
  have h1 : i=u := hiu.eq_of_lt_of_lt (by omega) (by omega)
  have h2 : j=v := by omega
  rw [slopeJump,hL.derivWithin (uniqueDiffWithinAt_Iio x),
    hR.derivWithin (uniqueDiffWithinAt_Ioi x),hf,h1,h2]

theorem arithmetic :
    LocallyLipschitzOn (Ioo (0:ℝ) 1) G ∧
    (∀ x ∈ Ioo (0:ℝ) 1, DifferentiableWithinAt ℝ G (Iio x) x ∧
      DifferentiableWithinAt ℝ G (Ioi x) x ∧ (DifferentiableAt ℝ G x ↔ Irrational x)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p s u : ℕ, 0 < p → p < s → p.Coprime s →
      0 < u → u < s → p*u ≡ 1 [MOD s] →
      let v := s-u
      let J₀ := slopeJump (p/(s:ℝ))
      J₀ = 2 * (s:ℝ) * (2 - 2*π/s * cot (π/s)) *
        (π^2/((s:ℝ)^2 * sin (π*u/s)^2) - 1/(u:ℝ)^2 - 1/(v:ℝ)^2) ∧
      0 < J₀ ∧ c/(s:ℝ)^3 ≤ J₀ ∧ J₀ ≤ C/(s:ℝ)^3 := by
  refine ⟨locallyLipschitzOn_G,fun x hx =>
    ⟨(one_sided hx).1,(one_sided hx).2,differentiableAt_G_iff hx⟩,?_⟩
  obtain ⟨c,C,hc,hC,ht⟩ := jump_bounds
  refine ⟨c,C,hc,hC,?_⟩
  intro p s u hp hps hr hu hus hi
  have hs : 0 < s := by omega
  have hx : (p:ℝ)/s ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast hps)⟩
  have hv : 0 < s-u := by omega
  have he : u+(s-u) = s := by omega
  dsimp only
  rw [inv_jump hx hs (div_mul_cancel₀ _ (by positivity)) hr hu hv he hi]
  exact ⟨jump_formula hu hv he,jump_pos hu hv,ht u _ _ hu hv he⟩

def fillingTerm (a : ℝ) (n : ℕ) := 1 / ((n+1:ℝ)+a)^2

theorem filling_series {u s : ℕ} (hs : 0 < s) :
    HasSum (fillingTerm ((u:ℝ)/s)) ((s:ℝ)^2 * squareSeries u s) := by
  have hh := ((summable_square (v:=u) hs).hasSum).mul_left ((s:ℝ)^2)
  unfold squareSeries
  convert hh using 1
  funext j
  simp only [fillingTerm,frac]
  have h : (j+1:ℝ)+(u:ℝ)/s = ((u:ℝ)+(j+1:ℝ)*s)/s := by field_simp <;> ring
  rw [h,div_pow,div_div_eq_mul_div,one_mul,div_pow,one_pow,mul_one_div]

/-- Both terminal rows contribute, also when the lengths both equal one. -/
theorem intro_jump {x : ℝ} {p s : ℕ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (he : x*s = p) (hr : Nat.Coprime p s) :
    let t := state x s
    let U := (t.v:ℝ)/s
    let V := (t.u:ℝ)/s
    Summable (fun j => fillingTerm U j + fillingTerm V j) ∧
    slopeJump x = 4/(s:ℝ) * (1-π/s*cot (π/s)) *
      ∑' j, (fillingTerm U j + fillingTerm V j) := by
  let t := state x s
  have ha : t.u+t.v=s := rational_lengths hx hs he hr
  have hi : p*t.v ≡ 1 [MOD s] := by
    rw [t.tie_inverse (state_active hx s) hs he hr (state_tie hx hs he)]
    simp [Nat.ModEq]
  have h := (filling_series (u:=t.v) hs).add (filling_series (u:=t.u) hs)
  have hv : t.v+t.u=s := by omega
  refine ⟨h.summable,?_⟩
  rw [h.tsum_eq,inv_jump hx hs he hr t.hv t.hu hv hi,jump_series t.hv t.hu,← Nat.cast_add,hv,
    J_eq (by positivity),←mul_div_assoc,mul_one,←mul_div_assoc,mul_one]
  field_simp
  ring

end XXZ.Paper93B
end
