/- Port of this project's lean/XXZ/BetheAnalyticSitePencil.lean to Lean 4.36. -/
import XXZ.BetheSectorSiteInversion
import XXZ.FcLiftedPencil
import XXZ.BethePairedGeometry

/-! Ordered analytic site shifts for a polynomial deformation at the
paired inhomogeneities, and avoidance of the poles of the scalar
inversion formula. -/
noncomputable section
open Complex Filter Finset Polynomial Function
open scoped Topology Polynomial
namespace XXZ.Bethe

private theorem local_site_implicit (F P : ℂ[X]) (d : ℂ)
    (root : F.eval (cosh (2*d))=0) (simple : F.derivative.eval (cosh (2*d))≠0)
    (sine : sinh (2*d)≠0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0=d ∧ ∀ᶠ s in 𝓝 0,
      (F+C s*(P-F)).eval (cosh (2*g s))=0 := by
  let H (p : ℂ × ℂ) := F.eval (cosh (2*p.2)) + p.1*(P.eval (cosh (2*p.2))-F.eval (cosh (2*p.2)))
  have ac : AnalyticAt ℂ cosh (2*d) :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr differentiable_cosh) _ (Set.mem_univ _)
  have d2 : AnalyticAt ℂ (fun p : ℂ × ℂ => 2*p.2) (0,d) :=
    analyticAt_const.mul analyticAt_snd
  have ch : AnalyticAt ℂ (fun p : ℂ × ℂ => cosh (2*p.2)) (0,d) :=
    AnalyticAt.fun_comp_of_eq (g:=cosh) (f:=fun p : ℂ × ℂ => 2*p.2) ac d2 rfl
  have af : AnalyticAt ℂ (fun p : ℂ × ℂ => F.eval (cosh (2*p.2))) (0,d) := by
    simpa [Polynomial.coe_aeval_eq_eval] using ch.aeval_polynomial F
  have ap : AnalyticAt ℂ (fun p : ℂ × ℂ => P.eval (cosh (2*p.2))) (0,d) := by
    simpa [Polynomial.coe_aeval_eq_eval] using ch.aeval_polynomial P
  have hA : AnalyticAt ℂ H (0,d) := af.add (analyticAt_fst.mul (ap.sub af))
  have vert : HasDerivAt (fun z : ℂ => H (0,z)) (F.derivative.eval (cosh (2*d))*(sinh (2*d)*2)) d := by
    simpa [H] using! (F.hasDerivAt _).comp d (((hasDerivAt_id d).const_mul 2).ccosh)
  have hd : fderiv ℂ H (0,d) (0,1) = F.derivative.eval (cosh (2*d))*(sinh (2*d)*2) :=
    (hA.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:ℂ),z)) d
      ((hasDerivAt_const d (0:ℂ)).prodMk (hasDerivAt_id d))).unique vert
  obtain ⟨g,hg,h0,hroot,_⟩ := exists_analytic_implicit_simple_root hA (by simpa [H] using root)
    (hd ▸ mul_ne_zero simple (mul_ne_zero sine (by norm_num)))
  exact ⟨g,hg,h0,by simpa [H] using hroot⟩

/-- Analytic individual site shifts in their original order. The endpoint
polynomial need not have simple roots. -/
theorem analytic_site_shifts_near_paired {L : ℕ} (δ₀ : Fin L → ℂ) (P : ℂ[X])
    (mon : P.Monic) (deg : P.natDegree=L)
    (inj : Injective (fun i => cosh (2*δ₀ i))) (simple : ∀ i, sinh (2*δ₀ i)≠0) :
    ∃ δ : ℂ → Fin L → ℂ, (∀ i, AnalyticAt ℂ (fun s => δ s i) 0 ∧ δ 0 i=δ₀ i) ∧
      ∀ᶠ s in 𝓝 0, latticeSitePolynomial (δ s)=latticeSitePolynomial δ₀+
        C s*(P-latticeSitePolynomial δ₀) := by
  classical
  let v := fun i => cosh (2*δ₀ i)
  let F := latticeSitePolynomial δ₀
  have nod : F=Lagrange.nodal univ v := rfl
  have nv (i : Fin L) : F.eval (v i)=0 := nod ▸ Lagrange.eval_nodal_at_node (mem_univ _)
  have nd (i : Fin L) : F.derivative.eval (v i)≠0 := by
    rw [nod,Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i)]
    exact Lagrange.eval_nodal_not_at_node (fun j hj eq => (mem_erase.mp hj).1 (inj eq.symm))
  choose g hAn h0 hr using (fun i => local_site_implicit F P (δ₀ i) (nv i) (nd i) (simple i))
  let x := fun s i => cosh (2*g i s)
  have ct (i) : ContinuousAt (fun s => x s i) 0 :=
    continuous_cosh.continuousAt.comp (continuousAt_const.mul (hAn i).continuousAt)
  have fi : ∀ᶠ s in 𝓝 0, Injective (x s) := by
    have pairs (i j : Fin L) : ∀ᶠ s in 𝓝 0, i≠j → x s i≠x s j := by
      by_cases eq : i=j
      · exact .of_forall (fun _ h => (h eq).elim)
      · have ne : x 0 i ≠ x 0 j := by simpa [x,h0] using (inj.ne eq)
        exact (((ct i).sub (ct j)).eventually_ne (sub_ne_zero.mpr ne)).mono
          (fun _ h _ => sub_ne_zero.mp h)
    filter_upwards [Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (pairs i))] with s hs
    exact fun i j eq => by_contra (fun ne => hs i j ne eq)
  have mf : F.Monic := nod ▸ Lagrange.nodal_monic
  have df : F.natDegree=L := by simp [nod]
  obtain ⟨hm,hdeg⟩ := liftedSitePencil_monic_degree mf mon (deg.trans df.symm)
  refine ⟨fun s i => g i s,fun i => ⟨hAn i,h0 i⟩,?_⟩
  filter_upwards [fi,Filter.eventually_all.mpr hr] with s hs roots
  have m := hm.map (evalRingHom s)
  have d := (hm.natDegree_map (evalRingHom s)).trans (hdeg.trans df)
  change Lagrange.nodal univ (x s)=F+C s*(P-F)
  rw [←liftedSitePencil_eval]
  apply Polynomial.eq_of_degree_le_of_eval_index_eq (v:=x s) univ hs.injOn
  · simp
  · rw [Lagrange.degree_nodal,degree_eq_natDegree m.ne_zero,d]
    simp
  · exact Lagrange.nodal_monic.trans m.symm
  · intro i _
    rw [Lagrange.eval_nodal_at_node (mem_univ _),liftedSitePencil_eval]
    exact (roots i).symm

private theorem pencil_eventually_nonzero_at_value {L : ℕ} (δ₀ : Fin L → ℂ)
    (P : ℂ[X]) (avoid : ∀ i, P.eval (cosh (2*δ₀ i)) ≠ 0) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), (latticeSitePolynomial δ₀+C s*(P-latticeSitePolynomial δ₀)).eval c≠0 := by
  let F := latticeSitePolynomial δ₀
  by_cases hf : F.eval c=0
  · have hp : P.eval c≠0 := by
      change (∏ i, (X-C (cosh (2*δ₀ i)))).eval c=0 at hf
      simp only [eval_prod,eval_sub,eval_X,eval_C,prod_eq_zero_iff] at hf
      obtain ⟨i,_,eq⟩ := hf
      exact (sub_eq_zero.mp eq).symm ▸ avoid i
    filter_upwards [self_mem_nhdsWithin] with s ns
    change (F+C s*(P-F)).eval c≠0
    simpa only [eval_add,eval_mul,eval_C,eval_sub,hf,zero_add,sub_zero] using
      mul_ne_zero (show s≠0 from ns) hp
  · have ne : ContinuousAt (fun s : ℂ => F.eval c+s*(P.eval c-F.eval c)) 0 := by fun_prop
    exact nhdsWithin_le_nhds (by simpa [F] using! ne.eventually_ne (by simpa using hf))

/-- Every fixed forbidden value of cosh(2δ) is eventually avoided. In
particular this applies to all rapidity nodes and to ±cosh η. -/
theorem site_shifts_eventually_avoid {L : ℕ} (δ₀ : Fin L → ℂ) (P : ℂ[X])
    (avoid : ∀ i, P.eval (cosh (2*δ₀ i))≠0) (δ : ℂ → Fin L → ℂ)
    (pol : ∀ᶠ s in 𝓝 0, latticeSitePolynomial (δ s)=latticeSitePolynomial δ₀+
      C s*(P-latticeSitePolynomial δ₀)) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ j, cosh (2*δ s j)≠c := by
  filter_upwards [nhdsWithin_le_nhds pol,pencil_eventually_nonzero_at_value δ₀ P avoid c] with s hs nz
  intro j eq
  apply nz
  rw [←hs,latticeSitePolynomial,eval_prod]
  apply prod_eq_zero (mem_univ j)
  simp [eq]

private theorem sinh_pair_of_distinct_nodes {u v : ℂ} (h : cosh (2*u) ≠ cosh (2*v)) :
    sinh (u+v) ≠ 0 ∧ sinh (u-v) ≠ 0 := by
  have eq : cosh (2*u)-cosh (2*v)=2*sinh (u+v)*sinh (u-v) := by
    rw [show 2*u=(u+v)+(u-v) by ring,show 2*v=(u+v)-(u-v) by ring,
      cosh_add (u+v) (u-v),cosh_sub (u+v) (u-v)]
    ring
  have hn : 2*sinh (u+v)*sinh (u-v) ≠ 0 := eq ▸ sub_ne_zero.mpr h
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hn), right_ne_zero_of_mul hn⟩

private theorem sinh_boundary_of_avoid {η z : ℂ} (plus : cosh (2*z)≠cosh η)
    (minus : cosh (2*z)≠ -cosh η) : sinh (2*z+η)≠0 ∧ sinh (2*(-z)+η)≠0 := by
  have ne : cosh (2*η) ≠ cosh (2*(2*z)) := by
    intro eq
    rw [cosh_two_mul η,cosh_two_mul (2*z)] at eq
    have fac : (cosh (2*z)-cosh η)*(cosh (2*z)+cosh η)=0 := by
      linear_combination (cosh_sq_sub_sinh_sq (2*z)-cosh_sq_sub_sinh_sq η-eq)/2
    rcases mul_eq_zero.mp fac with h|h
    · exact plus (sub_eq_zero.mp h)
    · exact minus (eq_neg_of_add_eq_zero_left h)
  obtain ⟨a,b⟩ := sinh_pair_of_distinct_nodes ne
  exact ⟨by simpa only [add_comm η] using a,by simpa only [show η-2*z=2*(-z)+η by ring] using b⟩

/-- Every denominator used in the operator and scalar inversion identity
is simultaneously nonzero at all sites near the paired point. -/
theorem site_inversion_denominators_near_paired {L m : ℕ} (δ₀ : Fin L → ℂ)
    (P : ℂ[X]) (avoid : ∀ i, P.eval (cosh (2*δ₀ i))≠0) (δ : ℂ → Fin L → ℂ)
    (pol : ∀ᶠ s in 𝓝 0, latticeSitePolynomial (δ s)=latticeSitePolynomial δ₀+
      C s*(P-latticeSitePolynomial δ₀)) (η : ℂ) (A : Fin m → ℂ) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ j,
      sinh (2*δ s j+η)≠0 ∧ sinh (2*(-δ s j)+η)≠0 ∧
      ∀ i, sinh (A i-δ s j)≠0 ∧ sinh (A i+δ s j)≠0 ∧
        sinh ((A i+η)-δ s j)≠0 ∧ sinh ((A i+η)+δ s j)≠0 := by
  let good := site_shifts_eventually_avoid δ₀ P avoid δ pol
  filter_upwards [good (cosh η),good (-cosh η),
      Filter.eventually_all.mpr (fun i => (good (cosh (2*A i))).and (good (cosh (2*(A i+η)))))]
    with s h₁ h₂ rapidities j
  obtain ⟨p,n⟩ := sinh_boundary_of_avoid (h₁ j) (h₂ j)
  refine ⟨p,n,fun i => ?_⟩
  obtain ⟨b,a⟩ := sinh_pair_of_distinct_nodes ((rapidities i).1 j).symm
  obtain ⟨d,c⟩ := sinh_pair_of_distinct_nodes ((rapidities i).2 j).symm
  exact ⟨a,b,c,d⟩

private theorem cosh_pair_of_avoid {η z : ℂ} (avoid : cosh (2*z)≠ -cosh (2*η)) :
    cosh (z+η)≠0 ∧ cosh (-z+η)≠0 := by
  have eq : cosh (2*z)+cosh (2*η)=2*cosh (z+η)*cosh (-z+η) := by
    rw [show 2*z=(z+η)-(-z+η) by ring,show 2*η=(z+η)+(-z+η) by ring,
      cosh_sub (z+η) (-z+η),cosh_add (z+η) (-z+η)]
    ring
  have hn : 2*cosh (z+η)*cosh (-z+η)≠0 := eq ▸ fun e => avoid (eq_neg_of_add_eq_zero_left e)
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hn),right_ne_zero_of_mul hn⟩

open XXZ.BetheFusion.FusedVector in
/-- Site shifts realizing the pencil at the physical fusion point. Both
spectral parameters at every site are regular on a punctured neighbourhood. -/
theorem exists_regular_paired_site_shifts {m : ℕ} (η : ℂ) (A : Fin m → ℂ)
    (endpoint : Fin (2*m) → ℂ)
    (distinct : Injective (siteNodes (exp η) (fun i => exp (2*A i))))
    (avoid : ∀ i, (latticeSitePolynomial endpoint).eval
      (siteNodes (exp η) (fun i => exp (2*A i)) i)≠0)
    (simple : ∀ j, sinh (2*pairShifts (siteOrder m) η A j)≠0) :
    let δ₀ := pairShifts (siteOrder m) η A
    ∃ δ : ℂ → Fin (2*m) → ℂ, (∀ j, Tendsto (fun s => δ s j) (𝓝 0) (𝓝 (δ₀ j))) ∧
      (∀ᶠ s in 𝓝 0, latticeSitePolynomial (δ s) = latticeSitePolynomial δ₀ +
        C s*(latticeSitePolynomial endpoint-latticeSitePolynomial δ₀)) ∧
      ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ j, TransferSpectralParameterRegular η A (δ s j) ∧
        TransferSpectralParameterRegular η A (-δ s j) := by
  let δ₀ := pairShifts (siteOrder m) η A
  let P := latticeSitePolynomial endpoint
  let n := siteNodes (exp η) (fun i => exp (2*A i))
  have nn := nodes_eq_siteNodes (η:=η) (t:=A) rfl (fun _ => rfl)
  have rep (j) : cosh (2*δ₀ j)=n (nodeIndex m ((siteOrder m).symm j)) := by
    rw [paired_cosh_eq,nn]
  have inj : Injective (fun j => cosh (2*δ₀ j)) := by
    intro j k eq
    change cosh (2*δ₀ j) = cosh (2*δ₀ k) at eq
    rw [rep j,rep k] at eq
    exact (siteOrder m).symm.injective (nodeIndex_injective m (distinct eq))
  have ps (j) : P.eval (cosh (2*δ₀ j))≠0 := rep j ▸ avoid _
  have pm : P.Monic := Lagrange.nodal_monic
  have pd : P.natDegree=2*m := by
    change (Lagrange.nodal univ (fun j => cosh (2*endpoint j))).natDegree=2*m
    simp
  obtain ⟨δ,ha,pol⟩ := analytic_site_shifts_near_paired δ₀ P pm pd inj simple
  refine ⟨δ,?_,pol,?_⟩
  · intro j
    change Tendsto _ (𝓝 0) (𝓝 (δ₀ j))
    rw [←(ha j).2]
    exact (ha j).1.continuousAt
  have good := site_shifts_eventually_avoid δ₀ P ps δ pol
  filter_upwards [site_inversion_denominators_near_paired δ₀ P ps δ pol η A,
      good (-cosh (2*(0:ℂ))), good (-cosh (2*η))] with s hs hzero hη j
  obtain ⟨pos,neg,roots⟩ := hs j
  obtain ⟨cp,cn⟩ := cosh_pair_of_avoid (hη j)
  obtain ⟨c₁,c₂⟩ := cosh_pair_of_avoid (hzero j)
  simp only [add_zero] at c₁ c₂
  refine ⟨⟨pos,c₁,cp,fun i => ?_⟩,⟨neg,c₂,cn,fun i => ?_⟩⟩
  · obtain ⟨a,_,_,d⟩ := roots i
    exact ⟨a,d,by rwa [add_comm],by simpa only [←neg_sub (A i),sinh_neg,neg_ne_zero] using a⟩
  · obtain ⟨_,b,c,_⟩ := roots i
    refine ⟨by simpa only [sub_neg_eq_add] using b,by simpa only [sub_eq_add_neg] using c,?_,?_⟩
    · simpa only [add_comm (-(δ s j)),sub_eq_add_neg] using c
    · simpa only [show -δ s j-A i= -(A i+δ s j) by ring,sinh_neg,neg_ne_zero] using b

end XXZ.Bethe
