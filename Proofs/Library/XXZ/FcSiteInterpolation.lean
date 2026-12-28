import XXZ.BetheInhomogeneousTransfer

/-! The two polynomial interpolations of §6.2 of the review.
At fixed spectral parameter the characteristic polynomial is assumed
polynomial along the line of site polynomials. For the second interpolation
the basis is fixed while the spectral parameter varies. Polynomiality
after clearing denominators and simultaneous triangularity are explicit. -/
noncomputable section
open Polynomial
namespace XXZ.Bethe

section Interpolation
variable {K ι : Type*} [Field K] [Fintype ι]

/-- For each sample one may choose a different matrix of the prescribed
characteristic polynomial. The endpoint matrix is prescribed in advance. -/
theorem spectrum_at_pencil_endpoint [DecidableEq ι] (H : K[X][X]) (p : K[X])
    (T : Matrix ι ι K) (he : T.charpoly = H.map (evalRingHom 1))
    (hs : Set.Infinite {s : K | ∃ M : Matrix ι ι K,
      M.charpoly = H.map (evalRingHom s) ∧ p.eval s ∈ spectrum K M}) :
    p.eval 1 ∈ spectrum K T := by
  have hz : H.eval p = 0 := by
    apply eq_of_infinite_eval_eq
    apply hs.mono
    rintro s ⟨M,hM,hm⟩
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hM, IsRoot] at hm
    change (evalRingHom s) (H.eval p) = eval s 0
    rw [eval_zero, ← eval_map_apply]
    exact hm
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, he, IsRoot]
  change (H.map (evalRingHom 1)).eval (evalRingHom 1 p) = 0
  rw [eval_map_apply, hz, map_zero]

/-- Entries are taken in one simultaneous triangular basis. The scalar
candidate and the diagonal entries are polynomials after multiplication
by the same nonzero scalar on the regular set S. -/
theorem common_diagonal_of_spectrum [LinearOrder ι] {α : Type*} {S : Set α}
    (T : α → Matrix ι ι K) (v d w : α → K)
    (P : (Matrix ι ι K)ˣ) (p : K[X]) (D : ι → K[X])
    (hw : Set.Infinite (w '' S))
    (hd : ∀ u ∈ S, d u ≠ 0)
    (hp : ∀ u ∈ S, p.eval (w u) = d u * v u)
    (hD : ∀ u ∈ S, ∀ i, (D i).eval (w u) = d u * (P.val * T u * P.val⁻¹) i i)
    (htri : ∀ u ∈ S, (P.val * T u * P.val⁻¹).IsUpperTriangular)
    (hs : ∀ u ∈ S, v u ∈ spectrum K (T u)) :
    ∃ i, p = D i ∧ ∀ u ∈ S, v u = (P.val * T u * P.val⁻¹) i i := by
  have hz : ∏ i, (p - D i) = 0 := by
    apply eq_of_infinite_eval_eq
    apply hw.mono
    rintro _ ⟨u,hu,rfl⟩
    have hm := hs u hu
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.charpoly_units_conj P (T u),
      Matrix.charpoly_of_isUpperTriangular _ (htri u hu), IsRoot, eval_prod] at hm
    obtain ⟨i,hi,he⟩ := Finset.prod_eq_zero_iff.mp hm
    rw [eval_sub, eval_X, eval_C] at he
    change (∏ i, (p - D i)).eval (w u) = eval (w u) 0
    rw [eval_prod, eval_zero]
    apply Finset.prod_eq_zero hi
    rw [eval_sub, hp u hu, hD u hu i, sub_eq_zero.mp he, sub_self]
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hz
  refine ⟨i, sub_eq_zero.mp hi, ?_⟩
  intro u hu
  apply mul_left_cancel₀ (hd u hu)
  rw [← hp u hu, ← hD u hu i, sub_eq_zero.mp hi]

end Interpolation

open Complex

/-! Same normalizations as the earlier BetheRegularTransferLimit,
BetheTransferEnergy, BetheSiteTransferEigenvalue and
BetheHomogeneousSpectralElimination modules. -/

def latticeSitePolynomial {L : ℕ} (δ : Fin L → ℂ) : ℂ[X] :=
  ∏ j, (X-C (cosh (2*δ j)))

def transferRootFirst (A η u : ℂ) :=
  (sinh ((A+η)-u)*sinh (A+u))/(sinh (A-u)*sinh ((A+η)+u))

def transferRootSecond (A η u : ℂ) :=
  (sinh (u+(A+η)+η)*sinh (u-A+η))/(sinh (u+(A+η))*sinh (u-A))

def transferSiteFactor (L : ℕ) (η : ℂ) (P : ℂ[X]) (y : ℂ) :=
  P.eval (cosh (2*y))/(2*sinh η^2)^L

def siteTransferEigenvalue (L : ℕ) {M : ℕ} (η : ℂ) (A : Fin M → ℂ) (P : ℂ[X]) (u : ℂ) :=
  (1+sinh η/sinh (2*u+η)) * transferSiteFactor L η P (u+η) *
      (∏ i, transferRootFirst (A i) η u) +
    transferSiteFactor L η P u * ((1-sinh η/sinh (2*u+η))*(∏ i, transferRootSecond (A i) η u))

theorem siteTransferEigenvalue_affine {L M : ℕ} (η u : ℂ) (A : Fin M → ℂ)
    (F G : ℂ[X]) (s : ℂ) :
    siteTransferEigenvalue L η A (F+C s*(G-F)) u =
      siteTransferEigenvalue L η A F u+s*(siteTransferEigenvalue L η A G u-
        siteTransferEigenvalue L η A F u) := by
  simp only [siteTransferEigenvalue,transferSiteFactor,eval_add,eval_mul,eval_C,eval_sub]
  ring

def physicalSitePencilParameters {L M : ℕ} (η u : ℂ) (A : Fin M → ℂ)
    (F G : ℂ[X]) : Set ℂ :=
  {s | ∃ δ : Fin L → ℂ, latticeSitePolynomial δ = F+C s*(G-F) ∧
    siteTransferEigenvalue L η A (latticeSitePolynomial δ) u ∈
      spectrum ℂ (inhomogeneousSectorTransfer L M η δ u)}

/-- Coefficients of the characteristic polynomial in the scalar deformation
parameter. The same H must work for all site lists on that line. -/
def SiteCharpolyPolynomial {L : ℕ} (M : ℕ) (η u : ℂ) (F G : ℂ[X]) : Prop :=
  ∃ H : ℂ[X][X], ∀ (s : ℂ) (δ : Fin L → ℂ),
    latticeSitePolynomial δ = F+C s*(G-F) →
    (inhomogeneousSectorTransfer L M η δ u).charpoly = H.map (evalRingHom s)

/-- The orders of the sites witnessing the infinitely many scalar
parameters can vary. The endpoint has exactly the given order δ. -/
theorem site_spectrum_at_ordered_endpoint {L M : ℕ} (η u : ℂ)
    (A : Fin M → ℂ) (F : ℂ[X]) (δ : Fin L → ℂ)
    (hc : SiteCharpolyPolynomial (L := L) M η u F (latticeSitePolynomial δ))
    (hw : (physicalSitePencilParameters (L := L) η u A F (latticeSitePolynomial δ)).Infinite) :
    siteTransferEigenvalue L η A (latticeSitePolynomial δ) u ∈
      spectrum ℂ (inhomogeneousSectorTransfer L M η δ u) := by
  obtain ⟨H,hH⟩ := hc
  let G := latticeSitePolynomial δ
  let v := fun Q => siteTransferEigenvalue L η A Q u
  let p := C (v F) + X*C (v G - v F)
  have he : p.eval 1 = v G := by simp [p]
  change v G ∈ _
  rw [← he]
  apply spectrum_at_pencil_endpoint H p _ (hH 1 δ (by simp))
  apply hw.mono
  rintro s ⟨y,hy,hs⟩
  refine ⟨_,hH s y hy,?_⟩
  rw [hy, siteTransferEigenvalue_affine] at hs
  simpa only [p,eval_add,eval_mul,eval_C,eval_X,v,G] using hs

/-- Index the sector in any fixed order when taking the triangular form. -/
def orderedSector {L M N : ℕ} (e : Sector L M ≃ Fin N) (η : ℂ) (δ : Fin L → ℂ) (u : ℂ) :=
  Matrix.reindex e e (inhomogeneousSectorTransfer L M η δ u)

/-- Combining both interpolations, a single joint diagonal character
matches the same prescribed candidate at every regular parameter. -/
theorem site_joint_diagonal {L M N : ℕ} {S : Set ℂ} (η : ℂ)
    (A : Fin M → ℂ) (F : ℂ[X]) (δ : Fin L → ℂ)
    (e : Sector L M ≃ Fin N) (P : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (d w : ℂ → ℂ) (p : ℂ[X]) (D : Fin N → ℂ[X])
    (hw : Set.Infinite (w '' S)) (hd : ∀ u ∈ S, d u ≠ 0)
    (hp : ∀ u ∈ S,
      p.eval (w u) = d u * siteTransferEigenvalue L η A (latticeSitePolynomial δ) u)
    (hD : ∀ u ∈ S, ∀ i, (D i).eval (w u) = d u *
      (P.val * orderedSector e η δ u * P.val⁻¹) i i)
    (htri : ∀ u ∈ S, (P.val * orderedSector e η δ u * P.val⁻¹).IsUpperTriangular)
    (hc : ∀ u ∈ S, SiteCharpolyPolynomial (L := L) M η u F (latticeSitePolynomial δ))
    (hwit : ∀ u ∈ S, (physicalSitePencilParameters (L := L) η u A F
      (latticeSitePolynomial δ)).Infinite) :
    ∃ i : Fin N, p = D i ∧ ∀ u ∈ S,
      siteTransferEigenvalue L η A (latticeSitePolynomial δ) u =
        (P.val * orderedSector e η δ u * P.val⁻¹) i i := by
  apply common_diagonal_of_spectrum (orderedSector e η δ)
    (fun u => siteTransferEigenvalue L η A (latticeSitePolynomial δ) u)
    d w P p D hw hd hp hD htri
  intro u hu
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, orderedSector, Matrix.charpoly_reindex,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact site_spectrum_at_ordered_endpoint η u A F δ (hc u hu) (hwit u hu)

end XXZ.Bethe
