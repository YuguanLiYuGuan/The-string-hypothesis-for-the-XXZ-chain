import XXZ.PhaseThreeShift
import XXZ.PhaseThreeLinkDet

/-! Step 61 rank, §§1–2. Filtered action, at every real parameter.
Matrices of degree k can increase the sum of positions by at most k.
Their entries on the last possible diagonal are realized by a member
of the transfer algebra at the requested real parameter. -/
noncomputable section
open Matrix Polynomial Finset
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

def directAt (n : ℕ) (x : ℝ) : Subalgebra ℝ (Mat n) :=
  Algebra.adjoin ℝ (Set.range (opCoeff n x))

theorem directAt_one (n : ℕ) : directAt n 1 = directAtOne n := by
  have e (j : ℕ) : opCoeff n 1 j =
      orderAtOne (n:=n) ⟨transferCoeff n j,transferCoeff_mem_order n j⟩ := by
    ext i k
    simp only [opCoeff,orderAtOne,Matrix.map_apply,realMap,coe_eval₂RingHom]
    exact (eval_map _ _).symm
  unfold directAt directAtOne
  rw [funext e]

def shifted (n k : ℕ) : Submodule ℝ (Mat n) where
  carrier := {A | (∀ s t, location t + k < location s → A s t = 0) ∧
    ∀ x, ∃ B ∈ directAt n x, ∀ s t, location t + k ≤ location s → B s t = A s t}
  zero_mem' := ⟨fun _ _ _ => rfl,fun _ => ⟨0,zero_mem _,fun _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro A B ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨fun s t h => by rw [Matrix.add_apply,ha _ _ h,hb _ _ h,add_zero],fun x => ?_⟩
    obtain ⟨P,hP,hp⟩ := ha' x
    obtain ⟨Q,hQ,hq⟩ := hb' x
    exact ⟨P+Q,add_mem hP hQ, fun s t h => congrArg₂ (· + ·) (hp s t h) (hq s t h)⟩
  smul_mem' := by
    rintro c A ⟨ha,ha'⟩
    refine ⟨fun s t h => by rw [Matrix.smul_apply,ha _ _ h,smul_zero],fun x => ?_⟩
    obtain ⟨P,hP,hp⟩ := ha' x
    exact ⟨c • P,(directAt n x).smul_mem hP c,fun s t h => congrArg (c • ·) (hp s t h)⟩

variable {n i j : ℕ} {A B : Mat n}

theorem shifted_realize (ha : A ∈ shifted n i) (x : ℝ) :
    ∃ T ∈ directAt n x, ∀ s t, location t + i ≤ location s → T s t = A s t :=
  ha.2 x

theorem shifted_mul (ha : A ∈ shifted n i) (hb : B ∈ shifted n j) :
    A*B ∈ shifted n (i+j) := by
  obtain ⟨ha0,ha1⟩ := ha
  obtain ⟨hb0,hb1⟩ := hb
  constructor
  · intro s t h
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases h1 : location k + i < location s
    · rw [ha0 _ _ h1,zero_mul]
    · rw [hb0 k t (by omega),mul_zero]
  intro x
  obtain ⟨P,hP,hp⟩ := ha1 x
  obtain ⟨Q,hQ,hq⟩ := hb1 x
  refine ⟨P*Q,mul_mem hP hQ,fun s t h => ?_⟩
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  by_cases h1 : location k + i ≤ location s
  · rw [hp _ _ h1]
    by_cases h2 : location t + j ≤ location k
    · rw [hq _ _ h2]
    · rw [ha0 s k (by omega),zero_mul,zero_mul]
  · rw [hq k t (by omega),hb0 k t (by omega),mul_zero,mul_zero]

theorem shifted_mono (h : i ≤ j) : shifted n i ≤ shifted n j := by
  rintro A ⟨ha,ha'⟩
  constructor
  · exact fun s t h0 => ha s t (by omega)
  intro x
  obtain ⟨P,hP,hp⟩ := ha' x
  exact ⟨P,hP,fun s t h0 => hp s t (by omega)⟩

theorem shifted_one (n : ℕ) : (1 : Mat n) ∈ shifted n 0 := by
  refine ⟨fun s t h => ?_,fun x => ⟨1,one_mem _,fun _ _ _ => rfl⟩⟩
  have hst : s ≠ t := by rintro rfl; omega
  exact Matrix.one_apply_ne hst

theorem shifted_coeff (n j : ℕ) : opCoeff n 0 j ∈ shifted n j := by
  refine ⟨opCoeff_support _ _,fun x => ⟨opCoeff n x j,
    Algebra.subset_adjoin (Set.mem_range_self j),fun s t h => ?_⟩⟩
  rcases h.eq_or_lt with he|hl
  · exact opCoeff_top x j s t he
  · rw [opCoeff_support _ _ _ _ hl,opCoeff_support _ _ _ _ hl]

theorem shifted_coeff_span (n j : ℕ) :
    Submodule.span ℝ (opCoeff n 0 '' Set.Iic j) ≤ shifted n j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  exact shifted_mono hk (shifted_coeff n k)

end XXZ.Step61.Fixed
