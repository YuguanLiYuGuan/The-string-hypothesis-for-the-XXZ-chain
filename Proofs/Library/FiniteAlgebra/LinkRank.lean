import XXZ.PhaseThreeWindowRank
import XXZ.PhaseThreeWindowSpectrum

/-! Step 61 fixed, §1, the paragraph following (2). Start with the original
columns, indexed by a group j and a word i. Independently in each group
replace its words by linearly independent linear combinations. Independence
of the complete family follows by collecting the coefficients of each
original column. No comparison between the displacements of the new
vectors is required. -/

noncomputable section
open Matrix Finset
namespace XXZ.Step61.Fixed
open Step33 Step34

theorem independent_group_combinations {J : Type} [Fintype J]
    {I K : J → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (K j)]
    {V : Type} [AddCommGroup V] [Module ℝ V]
    (v : ∀ j, I j → V)
    (hv : LinearIndependent ℝ (fun q : Σ j, I j => v q.1 q.2))
    (a : ∀ j, K j → I j → ℝ)
    (ha : ∀ j, LinearIndependent ℝ (a j)) :
    LinearIndependent ℝ (fun q : Σ j, K j => ∑ i, a q.1 q.2 i • v q.1 i) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc q
  let f (u : Σ j, I j) := ∑ k, c ⟨u.1, k⟩ * a u.1 k u.2
  have h : ∑ u : Σ j, I j, f u • v u.1 u.2 = 0 := by
    rw [← hc, Fintype.sum_sigma, Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    simp only [f, Finset.sum_smul, Finset.smul_sum, smul_smul]
    change (∑ x : I j, ∑ i : K j, (c ⟨j, i⟩ * a j i x) • v j x) =
      ∑ i : K j, ∑ x : I j, (c ⟨j, i⟩ * a j i x) • v j x
    rw [Finset.sum_comm]
  have hz := Fintype.linearIndependent_iff.mp hv f h
  have hk : ∑ k, c ⟨q.1, k⟩ • a q.1 k = 0 := by
    ext i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f] using hz ⟨q.1, i⟩
  exact Fintype.linearIndependent_iff.mp (ha q.1) _ hk q.2

variable {n : ℕ}

theorem apply_combination {ι : Type} [Fintype ι] (T : Mat n)
    (w : ι ↪ Word n) (e : ι → ℤ) :
    T *ᵥ combination w e = ∑ i, realVector e i • (T *ᵥ Pi.single (w i) 1) := by
  have h : combination w e = ∑ i, realVector e i • (Pi.single (w i) 1 : Word n → ℝ) := by
    ext s
    simp only [combination, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : w i = s
    · simp [hi]
    · simp [hi, Ne.symm hi]
  change T.mulVecLin (combination w e) = _
  rw [h, map_sum]
  simp only [map_smul, Matrix.mulVecLin_apply]

/-- Each j = (b,i) is one of the h_b operators of (2). -/
abbrev WindowGroup (n : ℕ) := Σ b : ↥(centralWindow n), Fin (multiplicity n b.val)

/-- k b is the number of inputs retained in each of the groups at b. -/
abbrev WindowColumn (n : ℕ) (k : ℕ → ℕ) :=
  Σ j : WindowGroup n, Fin (k j.1.val)

def windowSize (n : ℕ) (k : ℕ → ℕ) := ∑ b ∈ centralWindow n, multiplicity n b * k b

theorem card_windowColumn (n : ℕ) (k : ℕ → ℕ) :
    Fintype.card (WindowColumn n k) = windowSize n k := by
  rw [Fintype.card_sigma, Fintype.sum_sigma]
  simp only [Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  exact (sum_subtype (centralWindow n) (p := fun b => b ∈ centralWindow n)
    (fun _ => Iff.rfl) (fun b => multiplicity n b * k b)).symm

abbrev WindowWords (n : ℕ) :=
  ∀ b : ↥(centralWindow n), Fin b.val.centralBinom ↪ Word n

def OriginalRank (w : WindowWords n) (T : WindowGroup n → Mat n) : Prop :=
  LinearIndependent ℝ (fun u : WindowColumn n Nat.centralBinom =>
    T u.1 *ᵥ Pi.single (w u.1.1 u.2) 1)

theorem OriginalRank.combinations {w : WindowWords n} {T : WindowGroup n → Mat n}
    (h : OriginalRank w T) {k : ℕ → ℕ}
    (e : ∀ b : ↥(centralWindow n), Fin (k b.val) → Fin b.val.centralBinom → ℤ)
    (he : ∀ b, LinearIndependent ℝ (fun i => realVector (e b i))) :
    LinearIndependent ℝ (fun u : WindowColumn n k =>
      T u.1 *ᵥ combination (w u.1.1) (e u.1.1 u.2)) := by
  simp_rw [apply_combination]
  exact independent_group_combinations
    (I := fun j : WindowGroup n => Fin j.1.val.centralBinom)
    (K := fun j => Fin (k j.1.val)) (fun j i => T j *ᵥ Pi.single (w j.1 i) 1)
    h (fun j i => realVector (e j.1 i)) (fun j => he j.1)

end XXZ.Step61.Fixed
