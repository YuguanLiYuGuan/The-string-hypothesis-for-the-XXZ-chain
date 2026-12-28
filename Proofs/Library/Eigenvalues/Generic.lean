import Mathlib
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import XXZ.Step36Pencil

/-! Step 36, general part 5. Two inputs of Theorem A that hold for every complex pencil.

* `exists_aux`: an auxiliary polynomial `G` (a squarefree polynomial with the same zero set as
  the characteristic polynomial) whose denominator `Q = slopeDen` is not zero.
* `exists_complexFamily`: at every point `a` of the parameter plane the eigenvalues are analytic
  functions of `u`, where `z = a + u ^ N`. This is the only place where the external theorem
  `TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball` is used.

`exists_ball_ne_zero` and the application of the TauCeti theorem in `exists_family_of_discr`
follow the private lemma `exists_ball_avoiding_discr_roots` and lines 707-745 of
`PaperLib/Analysis/Matrix/RellichPerturbation.lean` (formal-papers commit 91adefe, Apache-2.0),
which are not exported there. Here the centre may be any complex number and the polynomial any
monic polynomial with nonzero discriminant. Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Pencil

/-- `ev` as a ring homomorphism. -/
def evHom (z E : ℂ) : ℂ[X][X] →+* ℂ := (evalRingHom E).comp (mapRingHom (evalRingHom z))

theorem evHom_apply (z E : ℂ) (q : ℂ[X][X]) : evHom z E q = ev q z E := rfl

section Aux
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The auxiliary polynomial exists for every pencil, and its denominator is not zero. -/
theorem exists_aux (A B : Matrix ι ι ℂ) :
    ∃ G : ℂ[X][X], Aux A B G ∧ slopeDen (charF A B) G ≠ 0 := by
  have hF : (charF A B).Monic := charF_monic A B
  obtain ⟨G, n, hsq, hdvd, hpow⟩ := exists_squarefree_dvd_pow_of_ne_zero hF.ne_zero
  have hdeg : G.natDegree ≤ Fintype.card ι := by
    rw [← charF_natDegree A B]
    exact natDegree_le_of_dvd hdvd hF.ne_zero
  have hvan : ∀ z E, ev (charF A B) z E = 0 → ev G z E = 0 := by
    intro z E h
    obtain ⟨c, hc⟩ := hpow
    have h2 := congrArg (evHom z E) hc
    rw [map_pow, map_mul, evHom_apply, evHom_apply, h, zero_mul] at h2
    exact eq_zero_of_pow_eq_zero h2
  have hdisc : G.discr ≠ 0 := hsq.discr_ne_zero
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, G.discr.eval z₀ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hdisc (Polynomial.funext fun z => by rw [hcon z, eval_zero])
  have hlc : IsUnit G.leadingCoeff := by
    obtain ⟨c, hc⟩ := hdvd
    have h1 := congrArg leadingCoeff hc
    rw [hF.leadingCoeff, leadingCoeff_mul] at h1
    exact IsUnit.of_mul_eq_one _ h1.symm
  have hsep : (G.map (evalRingHom z₀)).Separable :=
    (separable_map_iff_map_discr_ne_zero G (evalRingHom z₀)
      (hlc.map (evalRingHom z₀)).ne_zero).mpr hz₀
  refine ⟨G, ⟨hdeg, hvan⟩, fun h0 => ?_⟩
  have hd : (derivative G).natDegree ≤ (charF A B).natDegree := by
    rw [charF_natDegree]
    exact (natDegree_derivative_le G).trans ((Nat.sub_le _ _).trans hdeg)
  have hval := nrm_eval hF hd z₀
  unfold slopeDen at h0
  rw [h0, eval_zero] at hval
  refine Multiset.prod_ne_zero (fun hmem => ?_) hval.symm
  obtain ⟨E, hE, hE0⟩ := Multiset.mem_map.mp hmem
  have hroot : ev (charF A B) z₀ E = 0 := (mem_roots'.mp hE).2
  have hG0 : (G.map (evalRingHom z₀)).eval E = 0 := hvan z₀ E hroot
  have hder := hsep.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := E) hG0
  apply hder
  rw [derivative_map]
  exact hE0

end Aux

/-- A punctured disc around `a` on which a nonzero polynomial has no zero. -/
theorem exists_ball_ne_zero {D : ℂ[X]} (hD : D ≠ 0) (a : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z ∈ Metric.ball a R \ {a}, D.eval z ≠ 0 := by
  classical
  let S : Finset ℂ := D.roots.toFinset.erase a
  have hR : ∃ R : ℝ, 0 < R ∧ ∀ w ∈ S, R ≤ dist w a := by
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS (fun w => dist w a), ?_, fun w hw => Finset.inf'_le _ hw⟩
      rw [Finset.lt_inf'_iff]
      exact fun w hw => dist_pos.mpr (Finset.ne_of_mem_erase hw)
    · exact ⟨1, one_pos, fun w hw => absurd ⟨w, hw⟩ hS⟩
  obtain ⟨R, hRpos, hRle⟩ := hR
  refine ⟨R, hRpos, fun z hz hev => ?_⟩
  have hzS : z ∈ S :=
    Finset.mem_erase.mpr ⟨hz.2, Multiset.mem_toFinset.mpr ((mem_roots hD).mpr hev)⟩
  exact lt_irrefl _ ((hRle z hzS).trans_lt (Metric.mem_ball.mp hz.1))

/-- Puiseux factorization of a monic polynomial with nonzero discriminant at a point `a`. -/
theorem exists_family_of_discr {p : ℂ[X][X]} (hp : p.Monic) (hdisc : p.discr ≠ 0) (a : ℂ)
    {N : ℕ} (hN : N ≠ 0) (hdvd : p.natDegree.factorial ∣ N) :
    ∃ ρ : Fin p.natDegree → ℂ → ℂ, (∀ j, AnalyticAt ℂ (ρ j) 0) ∧
      ∀ᶠ u : ℂ in 𝓝 0, p.map (evalRingHom (a + u ^ N)) = ∏ j, (X - C (ρ j u)) := by
  obtain ⟨R, hRpos, hRne⟩ := exists_ball_ne_zero hdisc a
  let R' : ℝ := min R 1 / 2
  have hR'pos : 0 < R' := by positivity
  have hR'pow : R' ^ N ≤ R :=
    (pow_le_of_le_one hR'pos.le
      ((div_le_self (by positivity) (by norm_num)).trans (min_le_right R 1)) hN).trans
      ((div_le_self (by positivity) (by norm_num)).trans (min_le_left R 1))
  let U : Set ℂ := Set.univ
  have : ContractibleSpace U := convex_univ.contractibleSpace ⟨(0 : ℂ), trivial⟩
  have : SimplyConnectedSpace U := SimplyConnectedSpace.ofContractible U
  let F : ℂ × ℂ → ℂ[X] := fun b => p.map (evalRingHom (a + b.2))
  have hFan : ∀ i < p.natDegree, AnalyticOnNhd ℂ (fun b : ℂ × ℂ => (F b).coeff i) Set.univ :=
    fun i _ b _ => by
      simp only [F, coeff_map, coe_evalRingHom]
      have hpoly : AnalyticAt ℂ (fun z : ℂ => (p.coeff i).eval z) (a + b.2) := by
        simpa [eval_eq_sum_range] using
          Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analyticAt_id.pow k)
      exact hpoly.fun_comp (f := fun q : ℂ × ℂ => a + q.2) (x := b)
        (analyticAt_const.fun_add analyticAt_snd)
  have hFsep : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}), (F b).Separable := fun b hb => by
    have hz : a + b.2 ∈ Metric.ball a R \ {a} :=
      ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hb.2.1, by simpa using hb.2.2⟩
    refine (hp.map _).discr_ne_zero_iff.1 ?_
    rw [hp.discr_map]
    exact hRne _ hz
  obtain ⟨r, hr_an, hr_fac, -⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball
      (U := U) (F := F) (d := p.natDegree) (R := R) isOpen_univ
      (fun i hi => (hFan i hi).mono (Set.subset_univ _))
      (fun i hi => ((hFan i hi).mono (Set.subset_univ _)).continuousOn)
      (fun _ _ => hp.map _) (fun _ _ => hp.natDegree_map _) hFsep hN hR'pow hdvd
  refine ⟨fun j w => r j (0, w), fun j => ?_, ?_⟩
  · exact (hr_an j (0, 0) ⟨trivial, Metric.mem_ball_self hR'pos⟩).comp
      (analyticAt_const.prod analyticAt_id)
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR'pos] with w hw
    exact hr_fac (0, w) ⟨trivial, hw⟩

/-- A local root family of `p` along `u ↦ a + u ^ N`, with any number of members. -/
def HasFamily (p : ℂ[X][X]) (a : ℂ) (N : ℕ) : Prop :=
  ∃ (m : ℕ) (ρ : Fin m → ℂ → ℂ), (∀ j, AnalyticAt ℂ (ρ j) 0) ∧
    ∀ᶠ u : ℂ in 𝓝 0, p.map (evalRingHom (a + u ^ N)) = ∏ j, (X - C (ρ j u))

theorem HasFamily.mul {p q : ℂ[X][X]} {a : ℂ} {N : ℕ} (hp : HasFamily p a N)
    (hq : HasFamily q a N) : HasFamily (p * q) a N := by
  obtain ⟨m, ρ, hρ, hρf⟩ := hp
  obtain ⟨k, σ, hσ, hσf⟩ := hq
  refine ⟨m + k, Fin.append ρ σ, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
      exact hρ i
    · rw [Fin.append_right]
      exact hσ i
  · filter_upwards [hρf, hσf] with u h1 h2
    rw [Polynomial.map_mul, h1, h2, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- Every monic polynomial of degree at most `D` has a local root family with exponent `N`
when `D!` divides `N`. Irreducible polynomials have nonzero discriminant, and a reducible
monic polynomial is a product of two monic polynomials of smaller degree. -/
theorem hasFamily_of_monic (a : ℂ) {N D : ℕ} (hN : N ≠ 0) (hD : D.factorial ∣ N) :
    ∀ (n : ℕ) (p : ℂ[X][X]), p.Monic → p.natDegree = n → n ≤ D → HasFamily p a N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hdeg hnD
    by_cases h1 : p = 1
    · subst h1
      exact ⟨0, fun j => j.elim0, fun j => j.elim0, Filter.Eventually.of_forall fun u => by simp⟩
    by_cases hirr : Irreducible p
    · have hdisc : p.discr ≠ 0 := hirr.squarefree.discr_ne_zero
      obtain ⟨ρ, hρ, hρf⟩ := exists_family_of_discr hp hdisc a hN
        ((Nat.factorial_dvd_factorial (hdeg.le.trans hnD)).trans hD)
      exact ⟨p.natDegree, ρ, hρ, hρf⟩
    · rw [hp.irreducible_iff_natDegree] at hirr
      push_neg at hirr
      obtain ⟨f, g, hf, hg, hfg, hf0, hg0⟩ := hirr h1
      have hsum : f.natDegree + g.natDegree = n := by
        rw [← hdeg, ← hfg, hf.natDegree_mul hg]
      rw [← hfg]
      exact (ih f.natDegree (by omega) f hf rfl (by omega)).mul
        (ih g.natDegree (by omega) g hg rfl (by omega))

section Family
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Puiseux root families of a pencil exist at every point of the parameter plane. -/
theorem exists_complexFamily (A B : Matrix ι ι ℂ) (a : ℂ) :
    ∃ (N : ℕ) (ρ : ι → ℂ → ℂ), ComplexFamily A B a N ρ := by
  have hN : (Fintype.card ι).factorial ≠ 0 := Nat.factorial_ne_zero _
  obtain ⟨m, σ, hσ, hσf⟩ := hasFamily_of_monic a hN (dvd_refl _) (charF A B).natDegree
    (charF A B) (charF_monic A B) rfl (charF_natDegree A B).le
  have hm : Fintype.card ι = m := by
    have h0 := hσf.self_of_nhds
    have h1 := congrArg natDegree h0
    rw [charF_map, Matrix.charpoly_natDegree_eq_dim,
      natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C (σ j 0)] at h1
    simpa using h1
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq hm
  refine ⟨(Fintype.card ι).factorial, fun i => σ (e i), ⟨hN, fun i => hσ (e i), ?_⟩⟩
  filter_upwards [hσf] with u hu
  rw [← charF_map, hu]
  exact (Equiv.prod_comp e (fun j => X - C (σ j u))).symm

end Family

end XXZ.Pencil
