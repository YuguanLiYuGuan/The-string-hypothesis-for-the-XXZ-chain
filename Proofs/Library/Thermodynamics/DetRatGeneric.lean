import XXZ.PhaseFourDetRatCount

/-! Step 60 isotropic §2. Project the dummy output out of the general
fibre count. Its value can be fixed in advance so that the remaining
exceptional polynomial in the coefficients of c is nonzero. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Det.Isotropic.Rational
open Step61.Auxiliary
variable {m n : ℕ}

abbrev Vars (n m : ℕ) := Idx m (2*n-m+1)
abbrev Point (n m : ℕ) := Vars n m → ℂ
abbrev Base (n : ℕ) := MvPolynomial (Fin (2*n)) ℂ

def Good (n m : ℕ) (c : ℂ[X]) :=
  ∃ a : ℂ, Nonempty (Fin (Angle.dimension n m) ≃
      {x : Point n m // scalar x = a ∧ full 0 K x = X*c}) ∧
    ∀ x : Point n m, scalar x = a → full 0 K x = X*c →
      Function.Bijective (fderiv ℂ (fun z i => MvPolynomial.eval z (system K i)) x)

def linear (a : ℂ) (i : Vars n m) : Base n :=
  if h : 0 < eqIndex i ∧ eqIndex i ≤ 2*n then MvPolynomial.X ⟨eqIndex i-1,by omega⟩
  else MvPolynomial.C a

theorem linear_coeff (hm : m ≤ n) (a : ℂ) (c : ℂ[X]) (i : Vars n m) :
    MvPolynomial.eval (fun j => c.coeff j.val) (linear a i) =
      if eqIndex i = 0 then a else (X*c).coeff (eqIndex i) := by
  have hi : eqIndex i < m + (2*n-m+1) := (finSumFinEquiv i).isLt
  cases he : eqIndex i with
  | zero => simp [linear,he]
  | succ k =>
    have hk : 0 < k+1 ∧ k+1 ≤ 2*n := by omega
    simp [linear,he,hk.2]

theorem target_iff (hm : m ≤ n) (a : ℂ) {c : ℂ[X]} (hc : c.IsMonicOfDegree (2*n))
    (x : Point n m) :
    (∀ i, MvPolynomial.eval x (system K i) =
      MvPolynomial.eval (fun j => c.coeff j.val) (linear a i)) ↔
      scalar x = a ∧ full 0 K x = X*c := by
  have hf (i j : ℕ) : ((0:Kernel) i j).natDegree ≤ i+j := by simp
  have hg (i j : ℕ) := (head i j).1
  have h (i : Vars n m) :
      MvPolynomial.eval x (system K i) =
        if eqIndex i = 0 then scalar x else (full 0 K x).coeff (eqIndex i) := by
    rw [system,full_coeff _ _ hf hg]
    split <;> rfl
  simp only [h,linear_coeff hm]
  constructor
  · intro hy
    constructor
    · simpa [eqIndex] using hy (finSumFinEquiv.symm ⟨0,by omega⟩)
    ext l
    rcases lt_trichotomy l (m+(2*n-m+1)) with hl|hl|hl
    · by_cases hz : l = 0
      · rw [hz,constant_zero];simp
      simpa only [eqIndex,Equiv.apply_symm_apply,ite_eq_right hz] using
        hy (finSumFinEquiv.symm ⟨l,hl⟩)
    · rw [hl,top_one (by omega),show m+(2*n-m+1) = 2*n+1 by omega,coeff_X_mul,
        ←hc.1,coeff_natDegree,hc.2.leadingCoeff]
    rw [full_high _ _ hf hg _ _ hl]
    cases l with
    | zero => omega
    | succ k => rw [coeff_X_mul,coeff_eq_zero_of_natDegree_lt (by have := hc.1;omega)]
  rintro ⟨hs,he⟩ i
  rw [hs,he]

theorem reaches (hm : m ≤ n) (y : Point n m) :
    ∃ (a : ℂ) (x : Fin (2*n) → ℂ), ∀ i : Vars n m,
      MvPolynomial.eval x (linear a i) = y i := by
  refine ⟨y (finSumFinEquiv.symm ⟨0,by omega⟩),
    fun j => y (finSumFinEquiv.symm ⟨j.val+1,by omega⟩),?_⟩
  intro i
  have hi : eqIndex i < m + (2*n-m+1) := (finSumFinEquiv i).isLt
  rw [linear]
  split
  · next h =>
    rw [MvPolynomial.eval_X]
    exact congrArg y ((Equiv.symm_apply_eq _).mpr (Fin.ext (show eqIndex i-1+1 = eqIndex i by omega)))
  · next h =>
    rw [MvPolynomial.eval_C]
    exact congrArg y ((Equiv.symm_apply_eq _).mpr (Fin.ext (show 0 = eqIndex i by omega)))

theorem generic_one (hm : m ≤ n) :
    ∃ B : Base n, B ≠ 0 ∧ ∀ c : ℂ[X], c.IsMonicOfDegree (2*n) →
      MvPolynomial.eval (fun i => c.coeff i.val) B ≠ 0 → Good n m c := by
  obtain ⟨b,hb,he⟩ := (general_rat hm).2
  obtain ⟨y,hy⟩ : ∃ y : Point n m, MvPolynomial.eval y b ≠ 0 := by
    by_contra! h
    exact hb (MvPolynomial.funext fun y => by rw [h,map_zero])
  obtain ⟨a,x,hx⟩ := reaches hm y
  let B : Base n := MvPolynomial.eval₂ MvPolynomial.C (linear a) b
  have hv (z : Fin (2*n) → ℂ) : MvPolynomial.eval z B =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (linear a i)) b := by
    rw [show B = MvPolynomial.eval₂ MvPolynomial.C (linear a) b by rfl,
      MvPolynomial.eval_eval₂,show (MvPolynomial.eval z).comp MvPolynomial.C =
        RingHom.id ℂ by ext; simp,MvPolynomial.eval₂_id]
  refine ⟨B,fun hz => hy ?_,?_⟩
  · have hk := hv x
    rw [hz,map_zero,funext hx] at hk
    exact hk.symm
  intro c hc hn
  rw [hv] at hn
  obtain ⟨⟨e⟩,h⟩ := he _ hn
  exact ⟨a,⟨e.trans (Equiv.subtypeEquivRight (target_iff hm a hc))⟩,
    fun w hw hh => h w ((target_iff hm a hc w).mpr ⟨hw,hh⟩)⟩

theorem generic_good (n : ℕ) :
    ∃ B : Base n, B ≠ 0 ∧ ∀ c : ℂ[X], c.IsMonicOfDegree (2*n) →
      MvPolynomial.eval (fun i => c.coeff i.val) B ≠ 0 → ∀ m, m ≤ n → Good n m c := by
  choose B hB hb using fun j : Fin (n+1) => generic_one (Nat.le_of_lt_succ j.isLt)
  refine ⟨∏ j, B j,prod_ne_zero_iff.mpr (fun j _ => hB j),?_⟩
  intro c hc hn m hm
  rw [map_prod] at hn
  let i : Fin (n+1) := ⟨m,Nat.lt_succ_of_le hm⟩
  exact hb i c hc (prod_ne_zero_iff.mp hn i (mem_univ i))

end XXZ.Step65.Det.Isotropic.Rational

