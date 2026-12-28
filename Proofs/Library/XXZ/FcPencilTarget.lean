import XXZ.BetheSitePencilExponent
import XXZ.BetheSectorSpectralPolynomial

/-! Compare lean/XXZ/BetheSectorSpectralContinuation.lean.
Continue the spectral equation together with the entire polynomial in
the site coordinates. This preserves multiplicities at the endpoint. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Bethe

private def liftTest {L : ℕ} (F G : ℂ[X]) (z : ℂ) : MvPolynomial (Fin (L+1)) ℂ :=
  let Y (i : Fin L) := MvPolynomial.X (R := ℂ) i.castSucc
  (∏ i : Fin L, (2*Y i^2*MvPolynomial.C z - ((Y i)^4+1))) -
    (∏ i : Fin L, 2 * Y i^2) * (MvPolynomial.C (F.eval z) +
       MvPolynomial.X (Fin.last L) * (MvPolynomial.C (G.eval z) - MvPolynomial.C (F.eval z)))

private theorem liftTest_spec {L : ℕ} (F G : ℂ[X]) (z s : ℂ)
    (v : Fin (L+1) → ℂ) (δ : Fin L → ℂ) (hl : v (Fin.last L) = s)
    (he : ∀ i : Fin L, v i.castSucc = exp (δ i)) :
    MvPolynomial.eval v (liftTest F G z) = 0 ↔
      (latticeSitePolynomial δ).eval z = (F + C s*(G-F)).eval z := by
  have fact (i : Fin L) :
      2*exp (δ i)^2*z - (exp (δ i)^4+1) = 2*exp (δ i)^2*(z-cosh (2*δ i)) := by
    have h := cosh_site_quartic (δ i)
    rw [IsRoot,siteLiftQuartic_eval] at h
    linear_combination -h
  have hn : (∏ i : Fin L, 2 * exp (δ i)^2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero two_ne_zero (pow_ne_zero _ (exp_ne_zero _))
  rw [Finset.prod_mul_distrib] at hn
  simp only [liftTest,map_sub,map_prod,map_mul,map_add,map_pow,map_ofNat,map_one,
    MvPolynomial.eval_X,MvPolynomial.eval_C,he,hl, fact, Finset.prod_mul_distrib,
    sub_eq_zero,mul_right_inj' hn,latticeSitePolynomial,eval_prod,eval_sub,eval_add,
    eval_X,eval_C,eval_mul]

theorem physical_pencil_target {L M : ℕ} {η u : ℂ} {A : Fin M → ℂ} {δ θ : Fin L → ℂ}
    (inf : (physicalSitePencilParameters (L:=L) η u A (latticeSitePolynomial δ)
      (latticeSitePolynomial θ)).Infinite) :
    ∃ d : Fin L → ℂ, latticeSitePolynomial d = latticeSitePolynomial θ ∧
      siteTransferEigenvalue L η A (latticeSitePolynomial θ) u ∈
        spectrum ℂ (inhomogeneousSectorTransfer L M η d u) := by
  classical
  let a := fun i => cosh (2*δ i)
  let b := fun i => cosh (2*θ i)
  let F := latticeSitePolynomial δ
  let G := latticeSitePolynomial θ
  let Q := siteExponentPencil a b
  let c := fun H => siteTransferEigenvalue L η A H u
  let p : ℂ[X] := C (c F) + X * (C (c G) - C (c F))
  have pe (s : ℂ) : p.eval s = c (F + C s * (G-F)) := by
    simp only [p,c,siteTransferEigenvalue_affine,eval_add,eval_C,eval_mul,eval_X,eval_sub]
  let g := aeval (MvPolynomial.X (Fin.last L) : MvPolynomial (Fin (L+1)) ℂ) p
  obtain ⟨W,hW⟩ := exists_sector_spectral_polynomial (M:=M) η u g
  let U : Option ℂ → MvPolynomial (Fin (L+1)) ℂ := fun k => Option.elim k W (liftTest F G)
  have infW : Set.Infinite {s : ℂ | ∃ v, IsLiftedRootTuple Q s v ∧
        ∀ k, MvPolynomial.eval v (U k) = 0} := by
    apply inf.mono
    rintro s ⟨d,he,hs⟩
    let v : Fin (L+1) → ℂ := Fin.snoc (fun i => exp (d i)) s
    have last : v (Fin.last L) = s := Fin.snoc_last ..
    have rep (i : Fin L) : v i.castSucc = exp (d i) := Fin.snoc_castSucc ..
    refine ⟨v,⟨last,fun i => ?_⟩,?_⟩
    · rw [rep]; exact siteExponentPencil_exp_isRoot a b s d he i
    intro k
    cases k with
    | none =>
      apply (hW v d rep).mpr
      rw [show MvPolynomial.eval v g = p.eval s by simp only [g,eval_last_parameter,last],pe]
      change latticeSitePolynomial d = F + C s*(G-F) at he
      rwa [← he]
    | some z => exact (liftTest_spec F G z s v d last rep).mpr (congrArg (eval z) he)
  obtain ⟨v,hv,hp⟩ := lifted_root_zeros_of_infinite Q
    (siteExponentPencil_monic_degree a b).1 U infW 1
  let d (i : Fin L) := log (v i.castSucc)
  have hd (i : Fin L) : v i.castSucc = exp (d i) :=
    (exp_log (siteExponentPencil_root_ne_zero a b _ _ (hv.2 i))).symm
  have h1 : F + C 1*(G-F) = G := by simp
  refine ⟨d, Polynomial.funext fun z => ?_, ?_⟩
  · exact ((liftTest_spec F G z 1 v d hv.1 hd).mp (hp (some z))).trans (congrArg (eval z) h1)
  have hs := (hW v d hd).mp (hp none)
  simpa only [g,eval_last_parameter,hv.1,pe,h1] using hs

end XXZ.Bethe
