/- Port of this project's lean/XXZ/BethePairedSiteSpectrum.lean to Lean 4.36. -/
import XXZ.BetheJointStability
import XXZ.BethePairedInterpolation

noncomputable section
open Filter Matrix Module
open scoped Topology
namespace XXZ.Bethe

/-- One anchor and L moving interpolation nodes, one additional evaluation
point, and the L companion points in the inversion identities. -/
abbrev SiteSample (L : ℕ) := Fin (L+1) ⊕ Option (Fin L)

def sampleCoordinate {L : ℕ} (x : Fin (L+1) → ℂ) (v : Fin L → ℂ) (z : ℂ) :
    SiteSample L → ℂ := Sum.elim x (Option.elim' z v)

private theorem joint_values_polynomial {ι J : Type*} [Fintype ι] [DecidableEq ι] {L : ℕ}
    (A : J → Matrix ι ι ℂ) (u : J → ℂ) (χ : J → ℂ) (w : ι → ℂ) (wn : w≠0)
    (hw : ∀ i, (A i).mulVec w=χ i • w)
    (poly : ∀ i j, ∃ c : Fin (L+1) → ℂ, ∀ h, A h i j=evalTransferCoeffs c (u h)) :
    ∃ q : Fin (L+1) → ℂ, ∀ h, evalTransferCoeffs q (u h)=χ h := by
  classical
  obtain ⟨i,wi⟩ := Function.ne_iff.mp wn
  change w i≠0 at wi
  choose c repr using poly i
  refine ⟨fun d => (∑ j, c j d*w j)/w i,?_⟩
  intro h
  have eq := congrFun (hw h) i
  change (∑ j, A h i j*w j) = χ h*w i at eq
  have he : (∑ j, evalTransferCoeffs (c j) (u h)*w j)=χ h*w i := by simpa only [repr] using eq
  apply mul_right_cancel₀ wi
  rw [←he]
  simp only [evalTransferCoeffs,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc,div_mul_cancel₀ _ wi,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Persistence of the fused physical eigenvalue. A solution of the scalar
inversion equations is forced into the spectrum on a subsequence near the
paired lattice. All matrices may have multiple or defective eigenvalues. -/
theorem subsequence_paired_site_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {L : ℕ} (A : ℕ → SiteSample L → Matrix ι ι ℂ) (A₀ : SiteSample L → Matrix ι ι ℂ)
    (x : ℕ → Fin (L+1) → ℂ) (v : ℕ → Fin L → ℂ) (z : ℕ → ℂ)
    (p : ℕ → Fin (L+1) → ℂ) (x₀ : Fin (L+1) → ℂ) (v₀ a₀ : Fin L → ℂ)
    (χ₀ : SiteSample L → ℂ) (w₀ : ι → ℂ) (wn : w₀≠0) (seed : ∀ i, (A₀ i).mulVec w₀=χ₀ i • w₀)
    (comm : ∀ s i j, Commute (A s i) (A s j))
    (close : ∀ i, Tendsto (fun s => A s i) atTop (𝓝 (A₀ i)))
    (polys : ∀ s i j, ∃ c : Fin (L+1) → ℂ, ∀ h,
      A s h i j=evalTransferCoeffs c (sampleCoordinate (x s) (v s) (z s) h))
    (sites : ∀ j, Tendsto (fun s => x s j) atTop (𝓝 (x₀ j)))
    (centers : ∀ j, Tendsto (fun s => v s j) atTop (𝓝 (v₀ j)))
    (distinct : Function.Injective x₀) (nonzero : ∀ i, a₀ i≠0)
    (high : ∀ i, Tendsto (fun s => evalTransferCoeffs (p s) (v s i)) atTop (𝓝 (a₀ i)))
    (low : ∀ i : Fin L, χ₀ (.inl i.succ)=0)
    (anchor : ∀ᶠ s in atTop, A s (.inl 0) = evalTransferCoeffs (p s) (x s 0) • 1)
    (products : ∀ᶠ s in atTop, ∀ i : Fin L,
      A s (.inr (some i))*A s (.inl i.succ)=
        (evalTransferCoeffs (p s) (v s i)*evalTransferCoeffs (p s) (x s i.succ)) • 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ s in atTop,
      evalTransferCoeffs (p (φ s)) (z (φ s)) ∈ spectrum ℂ (A (φ s) (.inr none)) := by
  classical
  let e := Fintype.equivFin (SiteSample L)
  obtain ⟨φ,b,W,hφ,ok,lim⟩ := subsequence_joint_spectrum_tendsto
    (fun s j => A s (e.symm j)) (fun j => A₀ (e.symm j)) (fun s i j => comm s _ _)
    (fun j => close _) (fun j => χ₀ (e.symm j)) w₀ wn (fun j => seed _)
  let χ := fun s i => b s (e i)
  have eig (s i) : (A (φ s) i).mulVec (W s)=χ s i • W s := by simpa [χ] using (ok s).2 (e i)
  choose q qeq using fun s => joint_values_polynomial (A (φ s))
    (sampleCoordinate (x (φ s)) (v (φ s)) (z (φ s))) (χ s) (W s) (ok s).1 (eig s) (polys _)
  have hv (i : Fin L) : Tendsto (fun s => evalTransferCoeffs (q s) (x (φ s) i.succ)) atTop (𝓝 0) := by
    have val := lim (e (.inl i.succ))
    simp only [Equiv.symm_apply_apply,low] at val
    exact val.congr' (.of_forall fun s => (qeq s (.inl i.succ)).symm)
  have ha : ∀ᶠ s in atTop, evalTransferCoeffs (p (φ s)) (x (φ s) 0)=evalTransferCoeffs (q s) (x (φ s) 0) := by
    filter_upwards [hφ.tendsto_atTop anchor] with s a
    apply smul_left_injective ℂ (ok s).1
    have ev := eig s (.inl 0)
    rw [a,Matrix.smul_mulVec,Matrix.one_mulVec] at ev
    exact ev.trans (congrArg (· • W s) (qeq s (.inl 0)).symm)
  have hp : ∀ᶠ s in atTop, ∀ i, evalTransferCoeffs (p (φ s)) (v (φ s) i)*
        evalTransferCoeffs (p (φ s)) (x (φ s) i.succ) =
        evalTransferCoeffs (q s) (v (φ s) i)*evalTransferCoeffs (q s) (x (φ s) i.succ) := by
    filter_upwards [hφ.tendsto_atTop products] with s h
    intro i
    let a : SiteSample L := Sum.inr (some i)
    let d : SiteSample L := Sum.inl i.succ
    have eq := congrArg (fun K : Matrix ι ι ℂ => K.mulVec (W s)) (h i)
    rw [Matrix.smul_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,eig,Matrix.mulVec_smul,eig] at eq
    apply smul_left_injective ℂ (ok s).1
    apply eq.symm.trans
    change χ s d • χ s a • W s = _
    rw [smul_smul,mul_comm (χ s d),←qeq s a,←qeq s d]
    rfl
  have uniq := eventually_unique_paired_site_eigenvalue (fun s => x (φ s)) (fun s => v (φ s))
    (fun s => p (φ s)) q x₀ v₀ a₀ (fun j => (sites j).comp hφ.tendsto_atTop)
    (fun j => (centers j).comp hφ.tendsto_atTop) distinct nonzero
    (fun j => (high j).comp hφ.tendsto_atTop) hv ha hp
  refine ⟨φ,hφ,?_⟩
  filter_upwards [uniq] with s eq
  rw [eq]
  have val := qeq s (.inr none)
  change evalTransferCoeffs (q s) (z (φ s))=χ s (.inr none) at val
  rw [val]
  exact (XXZ.WallExchange.spectrum_mulVec_iff _ _).mpr ⟨W s,(ok s).1,eig s _⟩

end XXZ.Bethe
