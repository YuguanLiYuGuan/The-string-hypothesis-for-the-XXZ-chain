import XXZ.PhaseFourActual
import XXZ.PhaseFourSpectrumCounts

/-! Corollaries 3.4 and 3.5. The raw transfer eigenspace is taken over ℂ and
all spectral parameters u are imposed. Its dimension counts columns, not
distinct eigenvalues. The complete-string count is the degree of P in
Q = R (P ∘ λ), with no complete factor left in R. -/

noncomputable section
open Polynomial Filter Finset Matrix Module
open scoped Topology
namespace XXZ.Paper93B.Fluct
open Step33 Step34 Step37 Step60.Fusion Step61 Step61.Site Step61.Specialize
open Step61.Chart Step61.Orbit

variable {n s p : ℕ} {η : ℂ}
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

def rawSpace (n : ℕ) (η : ℂ) (f : ℂ → ℂ) : Submodule ℂ (Word n → ℂ) :=
  ⨅ u, Module.End.eigenspace (Step60.Fusion.T n η u).toLin' (f u)

theorem rawSpace_mem {f : ℂ → ℂ} {v : Word n → ℂ} :
    v ∈ rawSpace n η f ↔ ∀ u, Step60.Fusion.T n η u *ᵥ v = f u • v := by
  simp only [rawSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]

variable {W : FcMat n} {t : Word n → ℂ → ℂ}

theorem rawSpace_diagonal (hw : IsUnit W.det)
    (ht : ∀ i u, Step60.Fusion.T n η u *ᵥ (fun j => W j i) = t i u • (fun j => W j i))
    (f : ℂ → ℂ) (v : Word n → ℂ) :
    W *ᵥ v ∈ rawSpace n η f ↔ ∀ i, t i ≠ f → v i = 0 := by
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det W).mpr hw)
  have hd (u : ℂ) : Step60.Fusion.T n η u * W = W * diagonal (fun i => t i u) := by
    ext j i
    rw [mul_diagonal]
    exact (congrFun (ht i u) j).trans (mul_comm _ _)
  rw [rawSpace_mem]
  constructor
  · intro h i he
    by_contra hv
    apply he
    funext u
    have h' : diagonal (fun i => t i u) *ᵥ v = f u • v := by
      apply hi
      rw [mulVec_mulVec, ← hd, ← mulVec_mulVec, mulVec_smul, h]
    exact mul_right_cancel₀ hv (by
      simpa only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congrFun h' i)
  intro h u
  rw [mulVec_mulVec, hd, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  funext i
  by_cases he : t i = f
  · simp only [mulVec_diagonal, he, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec_diagonal, h i he, mul_zero, Pi.smul_apply, smul_zero]

/-- The coordinates in the simultaneous eigenbasis are arbitrary precisely
on the fibre with the specified transfer character. -/
theorem rawSpace_finrank (hw : IsUnit W.det)
    (ht : ∀ i u, Step60.Fusion.T n η u *ᵥ (fun j => W j i) = t i u • (fun j => W j i))
    (f : ℂ → ℂ) : finrank ℂ (rawSpace n η f) = Nat.card {i // t i = f} := by
  classical
  let res : rawSpace n η f →ₗ[ℂ] ({i // t i = f} → ℂ) :=
    { toFun := fun v i => (W⁻¹ *ᵥ (v : Word n → ℂ)) i.val
      map_add' := by intro v w; funext i; simp [mulVec_add]
      map_smul' := by intro c v; funext i; simp [mulVec_smul] }
  have inv (v : rawSpace n η f) : W *ᵥ (W⁻¹ *ᵥ (v : Word n → ℂ)) = v.val := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hw, one_mulVec]
  have off (v : rawSpace n η f) := (rawSpace_diagonal hw ht f (W⁻¹ *ᵥ v.val)).mp
    (by rw [inv]; exact v.property)
  have hin : Function.Injective res := by
    intro v w h
    have he : W⁻¹ *ᵥ v.val = W⁻¹ *ᵥ w.val := by
      funext i
      by_cases hi : t i = f
      · exact congrFun h ⟨i,hi⟩
      rw [off v i hi, off w i hi]
    exact Subtype.ext ((inv v).symm.trans ((congrArg (W *ᵥ ·) he).trans (inv w)))
  have hon : Function.Surjective res := by
    intro a
    let b := fun i => if hi : t i = f then a ⟨i, hi⟩ else 0
    have hb : W *ᵥ b ∈ rawSpace n η f :=
      (rawSpace_diagonal hw ht f b).mpr fun i hi => by simp [b, hi]
    refine ⟨⟨_,hb⟩, ?_⟩
    funext i
    change (W⁻¹ *ᵥ (W *ᵥ b)) i.val = a i
    rw [mulVec_mulVec, nonsing_inv_mul _ hw, one_mulVec]
    simp [b, i.property]
  rw [(LinearEquiv.ofBijective res ⟨hin,hon⟩).finrank_eq, Module.finrank_pi,
    Nat.card_eq_fintype_card]

theorem dimension_eq_multiplicity (g : Homogeneous n s p O H A B τ)
    (hs : 2 ≤ s) (hp : p.Coprime s) (i : Word n) :
    finrank ℂ (rawSpace n (angle p s) (τ i (angle p s))) = multiplicity O s p i := by
  have hη : Complex.sinh (angle p s) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < s) hp 1 (by omega) hs
  have hv (j : Word n) := g.values_iff hη j i
  have he : (fun j => Site.values O (Site.center p s) j = Site.values O (Site.center p s) i) =
      (fun j => τ j (angle p s) = τ i (angle p s)) := funext fun j => propext (hv j)
  unfold Specialize.multiplicity
  rw [he]
  exact rawSpace_finrank (t := fun j => τ j (angle p s)) g.frame.unit.self_of_nhds
    g.eigen.self_of_nhds _

theorem group_dimension (g : Homogeneous n s p O H A B τ)
    (hn : 0 < n) (hs : 2 ≤ s) (hp : p.Coprime s) (i : Word n) :
    finrank ℂ (rawSpace n (angle p s) (τ i (angle p s))) =
      (2 * level O s p i).choose (level O s p i) := by
  obtain ⟨_,_,he,_⟩ := frame_count g hn hs hp
  rw [dimension_eq_multiplicity g hs hp, ← he, Nat.centralBinom_eq_two_mul_choose]

/-- For any two factorizations into a residual polynomial and a monic
complete part, the residual polynomial labels the transfer character. -/
theorem transfer_iff_residual (g : Homogeneous n s p O H A B τ)
    (hn : 0 < n) (hs : 2 ≤ s) (hp : p.Coprime s) (i j : Word n)
    {R P S Q : ℂ[X]} (hr : R.Monic) (hr' : NoOrbit (orbitLambda s p) R)
    (hP : P.Monic) (hi : A i (angle p s) = R * P.comp (orbitLambda s p))
    (hS : S.Monic) (hS' : NoOrbit (orbitLambda s p) S)
    (hQ : Q.Monic) (hj : A j (angle p s) = S * Q.comp (orbitLambda s p)) :
    (∀ u, τ i (angle p s) u = τ j (angle p s) u) ↔ R = S := by
  rw [← funext_iff]
  exact g.transfer_iff hn hs hp (i:=i) (k:=j) ⟨hr,hr',P,hP,hi⟩ ⟨hS,hS',Q,hQ,hj⟩

/-- The cardinal counts characters of the transfer family itself. Since
the binomial coefficient is positive, the zero space cannot occur. -/
def groupCount (n : ℕ) (η : ℂ) (k : ℕ) : ℕ :=
  Nat.card {f : ℂ → ℂ // finrank ℂ (rawSpace n η f) = (2*k).choose k}

theorem groupCount_eq (g : Homogeneous n s p O H A B τ)
    (hs : 2 ≤ s) (hp : p.Coprime s) (k : ℕ) :
    groupCount n (angle p s) k = Spectrum.count O s p k := by
  have hη : Complex.sinh (angle p s) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < s) hp 1 (by omega) hs
  let V := Site.values O (Site.center p s)
  let ι := {a : Set.range V // Spectrum.size V a = k.centralBinom}
  let κ := {f : ℂ → ℂ // finrank ℂ (rawSpace n (angle p s) f) = k.centralBinom}
  choose j hj using fun a : ι => a.val.property
  let F : ι → κ := fun a => ⟨τ (j a) (angle p s),by
    rw [dimension_eq_multiplicity g hs hp]
    change Nat.card {l // V l = V (j a)} = k.centralBinom
    rw [hj]
    exact a.property⟩
  have hin : Function.Injective F := by
    intro a b he
    have h := (g.values_iff hη (j a) (j b)).mpr (congrArg Subtype.val he)
    exact Subtype.ext (Subtype.ext ((hj a).symm.trans (h.trans (hj b))))
  have hon : Function.Surjective F := by
    intro f
    have hf := rawSpace_finrank (t := fun i => τ i (angle p s)) g.frame.unit.self_of_nhds
      g.eigen.self_of_nhds f.val
    have hpos : 0 < Nat.card {i // τ i (angle p s) = f.val} := by
      rw [← hf,f.property]
      exact Nat.centralBinom_pos k
    obtain ⟨i,hi⟩ := Classical.choice (Nat.card_pos_iff.mp hpos).1
    have hm : multiplicity O s p i = k.centralBinom := by
      rw [← dimension_eq_multiplicity g hs hp,hi]
      exact f.property
    let a : ι := ⟨⟨V i,⟨i,rfl⟩⟩,hm⟩
    exact ⟨a,Subtype.ext (((g.values_iff hη (j a) i).mp (hj a)).trans hi)⟩
  rw [groupCount, ← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.card_congr (Equiv.ofBijective F ⟨hin,hon⟩).symm

/-- Identification with the complete factors, including k = 0. The auxiliary
transport preserves the degrees and the residual polynomials simultaneously. -/
theorem level_degree (g : Homogeneous n s p O H A B τ)
    (hn : 0 < n) (hs : 2 ≤ s) (hp : p.Coprime s) (i : Word n) :
    ∃ R P : ℂ[X], R.Monic ∧ NoOrbit (orbitLambda s p) R ∧ P.Monic ∧
      A i (angle p s) = R * P.comp (orbitLambda s p) ∧
      P.natDegree = level O s p i ∧ P.natDegree * s ≤ n := by
  have hv := g.variations hs hp
  have hreg (j : Word n) := (g.solution j).regularAt hs hp (hv j)
  unfold RegularAt at hreg
  choose k w x a hx ha hr using hreg
  obtain ⟨y,hy,e,he,hidx⟩ := transport hs hp (fun j => (hx j).bound) hr
    (fun j => (ha j).solved.self_of_nhds) (Specialize.separation g hs hp hv hx ha)
  let R := fun j => Chart.monic (x j).1
  have hR (j : Word n) : Residual s p (A j (angle p s)) (R j) :=
    ⟨(monic_degree _).1, (hx j).noOrbit, _, (Nearby.first_monic _).1, (hx j).first_eq⟩
  have hi (j : Word n) : Site.values O (Site.center p s) j = Site.values O (Site.center p s) i ↔
      project (e j) = project (e i) := by
    rw [g.characters hn hs hp hR, project_iff, hidx]
    unfold R
    rw [← (ha j).initial, ← (ha i).initial]
    rfl
  have hcard : multiplicity O s p i = Nat.centralBinom (k i) := by
    unfold Specialize.multiplicity
    rw [Nat.card_congr (e.subtypeEquiv
      (p := fun j => Site.values O (Site.center p s) j = Site.values O (Site.center p s) i)
      (q := fun b => Specialize.project b = Specialize.project (e i)) hi), sizes hy (project (e i))]
    change (2 * (e i).1.val).choose (e i).1.val = _
    rw [he, Nat.centralBinom_eq_two_mul_choose]
  have hl : level O s p i = k i := by
    rw [level, hcard]
    exact Function.leftInverse_invFun Nat.centralBinom_strictMono.injective _
  refine ⟨R i, Auxiliary.first (x i).2.1, (hR i).monic, (hx i).noOrbit,
    (Nearby.first_monic _).1, (hx i).first_eq, ?_, ?_⟩
  · rw [(Nearby.first_monic _).2, tsub_zero, hl]
  rw [(Nearby.first_monic _).2, tsub_zero]
  exact (hx i).bound

/-- The degree used in the law is independent of how the monic
factorization was found. This also covers repeated complete strings. -/
theorem degree_eq_level (g : Homogeneous n s p O H A B τ)
    (hn : 0 < n) (hs : 2 ≤ s) (hp : p.Coprime s) (i : Word n)
    {R P : ℂ[X]} (hr : R.Monic) (hno : NoOrbit (orbitLambda s p) R)
    (hP : P.Monic) (he : A i (angle p s) = R * P.comp (orbitLambda s p)) :
    P.natDegree = level O s p i := by
  obtain ⟨r,q,hr',hno',hq,he',hk,-⟩ := level_degree g hn hs hp i
  have hz : 0 < (orbitLambda s p).natDegree := by
    rw [(lambda_lead (by omega : 0 < s) p).2]
    omega
  have hu := NoOrbit.unique hz hno hno' hr hr' hP.ne_zero hq.ne_zero (he.symm.trans he')
  exact (congrArg Polynomial.natDegree hu.2).trans hk

/-- Count the actual lines first, before normalizing by the half-filled sector. -/
theorem level_count (g : Homogeneous n s p O H A B τ)
    (hn : 0 < n) (hs : 2 ≤ s) (hp : p.Coprime s) {k : ℕ} (hk : k ≤ n/s) :
    (univ.filter (fun i => level O s p i = k)).card =
      Nat.centralBinom k * Spectrum.count O s p k := by
  obtain ⟨y,hy,_,he⟩ := frame_count g hn hs hp
  have hx := he ℕ (fun l => if l = k then 1 else 0)
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one, sum_eq_single k] at hx
  · rw [hx, Spectrum.count_eq g hn hs hp hy hk, Nat.centralBinom_eq_two_mul_choose]
    simp [mul_comm]
  · intro l _ h
    simp [h]
  exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le hk))).elim

end XXZ.Paper93B.Fluct
