/- Port of this project's lean/XXZ/BethePairedPhysicalBranch.lean with BetheHomogeneousSpectralElimination to Lean 4.36. -/
import XXZ.BetheTransferPolynomial
import XXZ.BethePairedSiteSpectrum
import XXZ.BethePairedPolynomial
import XXZ.BetheSectorSiteInversion
import XXZ.BetheTransferContinuity
import XXZ.FcSiteInterpolation

noncomputable section
open Complex Filter Matrix Polynomial Function
open scoped Topology
namespace XXZ.Bethe

/-- Spectral witnesses along a net approaching a puncture give infinitely
many scalar parameters, even if the net was obtained by taking a subsequence. -/
theorem infinite_of_tendsto_punctured_parameters {ι : Type*} {f : Filter ι} [NeBot f]
    {s : ι → ℂ} {z : ℂ} {S : Set ℂ} (limit : Tendsto s f (𝓝[≠] z))
    (mem : ∀ᶠ i in f, s i ∈ S) : S.Infinite := by
  intro finite
  have avoid : ∀ᶠ u in 𝓝[≠] z, ∀ a∈finite.toFinset, u≠a :=
    finite.toFinset.eventually_all.mpr fun a _ =>
      nhdsWithin_compl_singleton_le z a self_mem_nhdsWithin
  obtain ⟨i,hi,ha⟩ := (mem.and (limit avoid)).exists
  exact ha _ (finite.mem_toFinset.mpr hi) rfl

private def signSite (b : Bool) (z : ℂ) := if b then z else -z

private theorem signSite_tendsto {ι : Type*} {f : Filter ι} (b : Bool)
    {v : ι → ℂ} {c : ℂ} (h : Tendsto v f (𝓝 c)) :
    Tendsto (fun i => signSite b (v i)) f (𝓝 (signSite b c)) := by
  cases b <;> simp only [signSite,Bool.false_eq_true,ite_false,ite_true]
  · exact h.neg
  · exact h

private theorem signSite_inversion {L M m : ℕ} {η : ℂ} (he : sinh η≠0)
    (δ : Fin L → ℂ) (A : Fin m → ℂ) (j : Fin L) (b : Bool)
    (rp : TransferSpectralParameterRegular η A (δ j))
    (rn : TransferSpectralParameterRegular η A (-δ j)) :
    inhomogeneousSectorTransfer L M η δ (-signSite b (δ j))*inhomogeneousSectorTransfer L M η δ (signSite b (δ j)) =
      (siteTransferEigenvalue L η A (latticeSitePolynomial δ) (-signSite b (δ j))*
       siteTransferEigenvalue L η A (latticeSitePolynomial δ) (signSite b (δ j))) • 1 := by
  have inv := sectorTransfer_site_inversion (M:=M) he δ A j rp.1 rn.1 (fun i =>
    ⟨(rp.2.2.2 i).1,by simpa [sub_neg_eq_add] using (rn.2.2.2 i).1,
     by simpa only [←sub_eq_add_neg] using (rn.2.2.2 i).2.1,(rp.2.2.2 i).2.1⟩)
  cases b
  · simp only [signSite,Bool.false_eq_true,ite_false,neg_neg]
    rw [(inhomogeneousSectorTransfer_commute L M η he δ (δ j) (-δ j)).eq,inv,mul_comm]
  · exact inv

private theorem coordinates_eval {L : ℕ} (X : ℂ → ℂ) (x : Fin (L+1) → ℂ) (v : Fin L → ℂ)
    (u : ℂ) (i : SiteSample L) :
    sampleCoordinate (fun j => X (x j)) (fun j => X (v j)) (X u) i=X (sampleCoordinate x v u i) := by
  rcases i with j|(_|j) <;> rfl

/-- The scalar polynomial along the site deformation is physical for infinitely
many deformation parameters, provided its paired endpoint has a joint
eigenvector and the L oriented zeros are distinct from each other and the anchor. -/
theorem infinite_physical_pencil_of_paired_polynomials {L m : ℕ} {η : ℂ} (he : sinh η≠0)
    (A : Fin m → ℂ) (u : ℂ) (ru : TransferSpectralParameterRegular η A u)
    (r0 : TransferSpectralParameterRegular η A 0)
    (δ₀ : Fin L → ℂ) (G P Q : ℂ[X]) (b : Fin L → Bool)
    (pd : P.natDegree≤L) (qd : Q.natDegree≤L)
    (pe : ∀ y, TransferSpectralParameterRegular η A y → P.eval (crossingVariable η y)=
      siteTransferEigenvalue L η A (latticeSitePolynomial δ₀) y)
    (qe : ∀ y, TransferSpectralParameterRegular η A y → Q.eval (crossingVariable η y)=
      siteTransferEigenvalue L η A G y)
    (w : Sector L m → ℂ) (wn : w≠0) (hw : ∀ y,
      (inhomogeneousSectorTransfer L m η δ₀ y).mulVec w=P.eval (crossingVariable η y) • w)
    (inj : Injective (Fin.cases (motive:=fun _ : Fin (L+1) => ℂ) (crossingVariable η 0)
      (fun j => crossingVariable η (if b j then δ₀ j else -δ₀ j))))
    (low : ∀ j, P.eval (crossingVariable η (if b j then δ₀ j else -δ₀ j))=0)
    (high : ∀ j, P.eval (crossingVariable η (-(if b j then δ₀ j else -δ₀ j)))≠0)
    (δ : ℂ → Fin L → ℂ) (conv : ∀ j, Tendsto (fun s => δ s j) (𝓝 0) (𝓝 (δ₀ j)))
    (pencil : ∀ᶠ s in 𝓝 0, latticeSitePolynomial (δ s)=latticeSitePolynomial δ₀+C s*(G-latticeSitePolynomial δ₀))
    (regular : ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ j, TransferSpectralParameterRegular η A (δ s j) ∧
      TransferSpectralParameterRegular η A (-δ s j)) :
    (physicalSitePencilParameters (L:=L) η u A (latticeSitePolynomial δ₀) G).Infinite := by
  classical
  obtain ⟨j,jne⟩ := Function.ne_iff.mp wn
  let _ : Nonempty (Sector L m) := ⟨j⟩
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[≠] (0:ℂ))
  have ht0 := ht.mono_right nhdsWithin_le_nhds
  let U (d : Fin L → ℂ) : Fin (L+1) → ℂ := Fin.cases 0 (fun j => signSite (b j) (d j))
  let V (d : Fin L → ℂ) (j : Fin L) := -signSite (b j) (d j)
  let S (d : Fin L → ℂ) := sampleCoordinate (U d) (V d) u
  let x (d : Fin L → ℂ) (j) := crossingVariable η (U d j)
  let v (d : Fin L → ℂ) (j) := crossingVariable η (V d j)
  let D (k : ℕ) := δ (t k)
  let T (d : Fin L → ℂ) (i : SiteSample L) := inhomogeneousSectorTransfer L m η d (S d i)
  let B (s : ℂ) := P+C s*(Q-P)
  have bd (s) : (B s).natDegree≤L := by
    apply (natDegree_add_le ..).trans
    exact max_le pd ((natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (max_le qd pd)))
  let c (k : ℕ) (j : Fin (L+1)) := (B (t k)).coeff j.val
  have evalc (k z) : evalTransferCoeffs (c k) z=(B (t k)).eval z :=
    evalTransferCoeffs_of_polynomial _ (bd _) z
  have base (i) : Tendsto (fun k => D k i) atTop (𝓝 (δ₀ i)) := (conv i).comp ht0
  have ulim (i) : Tendsto (fun k => U (D k) i) atTop (𝓝 (U δ₀ i)) := by
    cases i using Fin.cases with
    | zero => exact tendsto_const_nhds
    | succ j => exact signSite_tendsto (b j) (base j)
  have vlim (i) : Tendsto (fun k => V (D k) i) atTop (𝓝 (V δ₀ i)) := (signSite_tendsto (b i) (base i)).neg
  have slim (i) : Tendsto (fun k => S (D k) i) atTop (𝓝 (S δ₀ i)) := by
    rcases i with j|(_|j)
    · exact ulim j
    · exact tendsto_const_nhds
    · exact vlim j
  have cx : Continuous (crossingVariable η) := by unfold crossingVariable; fun_prop
  have vl (i) : Tendsto (fun k => v (D k) i) atTop (𝓝 (v δ₀ i)) := (cx.tendsto _).comp (vlim i)
  have ba : ∀ᶠ k in atTop, ∀ y, TransferSpectralParameterRegular η A y →
      (B (t k)).eval (crossingVariable η y)=siteTransferEigenvalue L η A (latticeSitePolynomial (D k)) y := by
    filter_upwards [ht0 pencil] with k eq y ry
    rw [eq,siteTransferEigenvalue_affine,←pe y ry,←qe y ry]
    simp [B]
  have distinct : Injective (x δ₀) := by
    have eq : x δ₀=Fin.cases (motive:=fun _ : Fin (L+1) => ℂ) (crossingVariable η 0)
        (fun j => crossingVariable η (if b j then δ₀ j else -δ₀ j)) := by
      funext j; cases j using Fin.cases <;> rfl
    rwa [eq]
  obtain ⟨φ,hφ,mem⟩ := subsequence_paired_site_spectrum (T ∘ D) (T δ₀) (x ∘ D) (v ∘ D)
    (fun _ => crossingVariable η u) c (x δ₀) (v δ₀) (fun j => P.eval (v δ₀ j))
    (fun i => P.eval (crossingVariable η (S δ₀ i))) w wn (fun i => hw _) 
    (fun k i j => inhomogeneousSectorTransfer_commute _ _ η he _ _ _)
    (fun i => inhomogeneousSectorTransfer_tendsto_sites L m η base (slim i))
    (by
      intro k i j
      obtain ⟨R,rd,re⟩ := TransferPolynomial.sectorTransfer_polynomial L m he (D k)
      refine ⟨fun d => (R i j).coeff d.val,fun h => ?_⟩
      rw [evalTransferCoeffs_of_polynomial _ (rd i j)]
      change _=(R i j).eval (sampleCoordinate (fun j => crossingVariable η (U (D k) j))
        (fun j => crossingVariable η (V (D k) j)) (crossingVariable η u) h)
      rw [coordinates_eval (crossingVariable η) (U (D k)) (V (D k)) u h]
      exact (re _ i j).symm)
    (fun i => (cx.tendsto _).comp (ulim i)) vl distinct high
    (by
      intro i
      simp_rw [evalc]
      have p := (P.continuous.tendsto _).comp (vl i)
      have q := (Q.continuous.tendsto _).comp (vl i)
      simpa [B] using p.add (ht0.mul (q.sub p)))
    low
    (by
      filter_upwards [ba] with k hk
      rw [evalc]
      change _=(B (t k)).eval (crossingVariable η 0) • 1
      rw [hk 0 r0]
      apply sectorTransfer_eq_scalar_at_zero he
      · intro i; simpa using (r0.2.2.2 i).1
      · intro i; simpa using (r0.2.2.2 i).2.1)
    (by
      filter_upwards [ba,ht regular] with k hk regs j
      have r := regs j
      have rr : TransferSpectralParameterRegular η A (signSite (b j) (D k j)) ∧
          TransferSpectralParameterRegular η A (-signSite (b j) (D k j)) := by
        cases bb : b j
        · simpa only [signSite,Bool.false_eq_true,ite_false,neg_neg] using r.symm
        · exact r
      rw [evalc,evalc]
      change _ = ((B (t k)).eval (crossingVariable η (-signSite (b j) (D k j)))*
        (B (t k)).eval (crossingVariable η (signSite (b j) (D k j)))) • 1
      rw [hk _ rr.2,hk _ rr.1]
      exact signSite_inversion he (D k) A j (b j) r.1 r.2)
  apply infinite_of_tendsto_punctured_parameters (ht.comp hφ.tendsto_atTop)
  filter_upwards [mem,hφ.tendsto_atTop ba,(ht0.comp hφ.tendsto_atTop) pencil] with k h eq hp
  refine ⟨D (φ k),hp,?_⟩
  rwa [evalc,eq u ru] at h

end XXZ.Bethe
