import XXZ.ArithmeticHeavy

/-! Step 61 §6. One may choose a different integral determinant on
each irreducible factor. No denominator enters, even when the roots
of the test polynomial have multiplicities. Uses the same version of
Gauss's lemma as ArithmeticHeavy. -/
noncomputable section
open Polynomial
namespace XXZ.Arithmetic

def AllReal (P : ℤ[X]) := ∀ z ∈ (polyC P).roots, (z.re:ℂ) = z

namespace AllReal

private theorem cast_twice (P : ℤ[X]) :
    (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) = polyC P := by
  rw [Polynomial.map_map,show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from
    Subsingleton.elim _ _]
  rfl

theorem orbit {P F : ℤ[X]} (hp : P.Monic) (hi : Irreducible P)
    {z : ℂ} (hz : z ∈ (polyC P).roots) (hne : (polyC F).eval z ≠ 0) :
    ∀ w ∈ (polyC P).roots, (polyC F).eval w ≠ 0 := by
  intro w hw he
  have hq := (hp.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
  have root (x : ℂ) (hx : x ∈ (polyC P).roots) :
      (P.map (algebraMap ℤ ℚ)).aeval x = 0 := by
    rw [aeval_def,eval₂_eq_eval_map,cast_twice]
    exact (mem_roots (polyC_ne_zero hp.ne_zero)).mp hx
  have hd : P.map (algebraMap ℤ ℚ) ∣ F.map (algebraMap ℤ ℚ) := by
    apply (hq.dvd_iff_aeval_eq_zero (root w hw)).mp
    rw [aeval_def,eval₂_eq_eval_map,cast_twice,he]
  have hh := (hq.dvd_iff_aeval_eq_zero (root z hz)).mpr hd
  rw [aeval_def,eval₂_eq_eval_map,cast_twice] at hh
  exact hne hh

private theorem combine {S : Multiset ℂ} {F : ℤ[X]} {a b : ℂ → ℝ}
    (h : ∀ z ∈ S, a z + 2*Real.log ‖(polyC F).eval z‖ ≤ b z) :
    (S.map a).sum + 2*(S.map (fun z => Real.log ‖(polyC F).eval z‖)).sum ≤ (S.map b).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    linarith only [h x (Multiset.mem_cons_self ..),ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))]

theorem sum_le (a b : ℂ → ℝ)
    (local_bound : ∀ y : ℝ, ∃ F : ℤ[X], (polyC F).eval (y:ℂ) ≠ 0 ∧
      ∀ x : ℝ, (polyC F).eval (x:ℂ) ≠ 0 →
        a x + 2*Real.log ‖(polyC F).eval (x:ℂ)‖ ≤ b x)
    (P : ℤ[X]) (hp : P.Monic) (hr : AllReal P) :
    ((polyC P).roots.map a).sum ≤ ((polyC P).roots.map b).sum := by
  induction P using (measure (fun P : ℤ[X] => P.natDegree)).wf.induction with
  | h P ih =>
    by_cases h₁ : P = 1
    · simp [h₁,polyC]
    by_cases hi : Irreducible P
    · by_cases hs : (polyC P).roots = 0
      · simp [hs]
      obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hs
      obtain ⟨F,hn,hb⟩ := local_bound z.re
      rw [hr z hz] at hn
      have nz := orbit hp hi hz hn
      have ht := log_resultant_lower P F hp.ne_zero nz
      have hm : (polyC P).Monic := hp.map _
      rw [hm.leadingCoeff,norm_one,Real.log_one,mul_zero] at ht
      apply le_trans _ (combine (S:=(polyC P).roots) (F:=F) (a:=a) (b:=b) ?_)
      · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) ht)
      intro w hw
      simpa only [hr w hw] using hb w.re (by rw [hr w hw];exact nz _ hw)
    rw [hp.irreducible_iff_natDegree] at hi
    obtain ⟨f,g,hf,hg,hfg,hdf,hdg⟩ : ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧ f*g=P ∧
        f.natDegree ≠ 0 ∧ g.natDegree ≠ 0 := by
      push Not at hi
      exact hi h₁
    have deg := congrArg Polynomial.natDegree hfg
    rw [natDegree_mul hf.ne_zero hg.ne_zero] at deg
    have roots : (polyC P).roots = (polyC f).roots + (polyC g).roots := by
      rw [←hfg,show polyC (f*g) = polyC f * polyC g from Polynomial.map_mul _]
      exact roots_mul (mul_ne_zero (polyC_ne_zero hf.ne_zero) (polyC_ne_zero hg.ne_zero))
    rw [roots,Multiset.map_add,Multiset.sum_add,Multiset.map_add,Multiset.sum_add]
    apply add_le_add
    · exact ih f (show f.natDegree < P.natDegree by omega) hf (fun z hz => hr z (by rw [roots];exact Multiset.mem_add.mpr (.inl hz)))
    · exact ih g (show g.natDegree < P.natDegree by omega) hg (fun z hz => hr z (by rw [roots];exact Multiset.mem_add.mpr (.inr hz)))

end AllReal
end XXZ.Arithmetic

