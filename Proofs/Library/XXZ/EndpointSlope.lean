import Mathlib
import XXZ.MatrixPencil
import Mathlib.Analysis.Calculus.Deriv.Slope

open Finset
noncomputable section
namespace XXZ

private def unlike {L M : ℕ} (s : Sector L M) (i j : Fin L) : ℕ :=
  if i ∈ s.val ↔ j ∈ s.val then 0 else 1

private def permuteSites {L M : ℕ} (e : Equiv.Perm (Fin L)) :
    Equiv.Perm (Sector L M) where
  toFun s := ⟨s.val.map e.toEmbedding, by simp [s.property]⟩
  invFun s := ⟨s.val.map e.symm.toEmbedding, by simp [s.property]⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    simp
  right_inv s := by
    apply Subtype.ext
    ext x
    simp

private theorem unlike_relabel {L M : ℕ} (e : Equiv.Perm (Fin L)) (i j : Fin L) :
    (∑ s : Sector L M, unlike s (e i) (e j)) = ∑ s : Sector L M, unlike s i j := by
  rw [← Equiv.sum_comp (permuteSites e) (fun s : Sector L M => unlike s (e i) (e j))]
  apply Finset.sum_congr rfl
  intro s _
  simp [unlike, permuteSites]

private theorem unlike_distinct_pairs {L M : ℕ} {i j a b : Fin L} (hij : i ≠ j) (hab : a ≠ b) :
    (∑ s : Sector L M, unlike s i j) = ∑ s : Sector L M, unlike s a b := by
  let p := Equiv.swap i a
  have hpi : p i = a := Equiv.swap_apply_left _ _
  have hj : p j ≠ a := by simpa only [← hpi, ne_eq, Equiv.apply_eq_iff_eq] using Ne.symm hij
  let q := Equiv.swap (p j) b
  have hqa : q a = a := Equiv.swap_apply_of_ne_of_ne hj.symm hab
  have hqb : q (p j) = b := Equiv.swap_apply_left _ _
  simpa only [Equiv.trans_apply, hpi, hqa, hqb] using
    (unlike_relabel (M := M) (p.trans q) i j).symm

private theorem sum_unlike_partners (n : ℕ) (s : Sector (2*n) n) (i : Fin (2*n)) :
    (∑ j, unlike s i j) = n := by
  classical
  by_cases hi : i ∈ s.val
  · simp only [unlike, hi, true_iff]
    have eqf : univ.filter (fun j : Fin (2*n) => j ∉ s.val) = s.valᶜ := by ext; simp
    have he (j : Fin (2*n)) : (if j ∈ s.val then 0 else 1 : ℕ) =
        if j ∉ s.val then 1 else 0 := by simp
    simp_rw [he]
    rw [Finset.sum_boole, eqf, Finset.card_compl, Fintype.card_fin, s.property]
    change 2*n - n = n
    omega
  · simp only [unlike, hi, false_iff, ite_not]
    have eqf : univ.filter (fun j : Fin (2*n) => j ∈ s.val) = s.val := by ext; simp
    rw [Finset.sum_boole,eqf,s.property]
    rfl

/-- Number of open-chain bonds joining unlike spins, as read from the configurations. -/
def domainWallCount {L M : ℕ} (s : Sector L M) : ℕ :=
  ∑ j : Fin (L-1), unlike s ⟨j.val, by have := j.isLt; omega⟩
    ⟨j.val + 1, by have := j.isLt; omega⟩

private theorem shifted_uniform_bond {L M : ℕ} (s : Sector L M) (j : Fin (L-1)) (z : ℂ) :
    bondContribution z 1 ((hop s j).map (fun _ => 1)) + z/2 =
      (z-1) * (unlike s ⟨j.val,by have := j.isLt; omega⟩
        ⟨j.val+1,by have := j.isLt; omega⟩ : ℂ) := by
  classical
  let a : Fin L := ⟨j.val,by have := j.isLt; omega⟩
  let b : Fin L := ⟨j.val+1,by have := j.isLt; omega⟩
  let σ := Equiv.swap a b
  let t : Sector L M := ⟨s.val.map σ.toEmbedding,by simp [s.property]⟩
  have ht : t = s ↔ (a ∈ s.val ↔ b ∈ s.val) := by
    constructor
    · intro e
      have he : a ∈ t.val ↔ a ∈ s.val := by rw [e]
      change a ∈ s.val.map σ.toEmbedding ↔ a ∈ s.val at he
      simpa [Finset.mem_map_equiv,σ] using he.symm
    · intro h
      apply Subtype.ext
      ext x
      change x ∈ s.val.map σ.toEmbedding ↔ x ∈ s.val
      rw [Finset.mem_map_equiv]
      by_cases ha : x = a
      · simpa [σ,ha] using h.symm
      by_cases hb : x = b
      · simpa [σ,hb] using h
      simp [σ,Equiv.swap_apply_of_ne_of_ne ha hb]
  change bondContribution z 1 ((if t=s then none else some t).map (fun _ => 1)) + z/2 =
    (z-1) * (unlike s a b : ℂ)
  by_cases h : a ∈ s.val ↔ b ∈ s.val <;> simp [ht,h,unlike,bondContribution]
  all_goals ring

/-- The shifted physical Hamiltonian on the equal-amplitude vector. -/
theorem shifted_openXXZ_uniform {L M : ℕ} (s : Sector L M) (z : ℂ) :
    openXXZ z (fun _ => 1) s + ((L-1 : ℕ) : ℂ)*z/2 =
      (z-1) * (domainWallCount s : ℂ) := by
  have h := Finset.sum_congr (s₁ := (univ : Finset (Fin (L-1)))) rfl
    (fun j _ => shifted_uniform_bond s j z)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at h
  unfold domainWallCount
  push_cast
  convert h using 1
  unfold openXXZ
  ring

/-- In the uniform half-filling state, the mean number of domain walls is L/2.
This identity clears the normalization denominator in the finite sum. -/
theorem sum_domainWallCount_halfFilling (n : ℕ) :
    (∑ s : Sector (2*n) n, domainWallCount s) = Fintype.card (Sector (2*n) n) * n := by
  classical
  rcases n with _ | n
  · simp [domainWallCount]
  let L := 2 * (n+1)
  let i : Fin L := ⟨0, by dsimp [L]; omega⟩
  let j : Fin L := ⟨1, by dsimp [L]; omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let k := ∑ s : Sector L (n+1), unlike s i j
  have hc (t : Fin L) : (∑ s : Sector L (n+1), unlike s i t) = if t = i then 0 else k := by
    split_ifs with h
    · subst t; simp [unlike]
    · exact unlike_distinct_pairs (Ne.symm h) hij
  have allPartners : (∑ t : Fin L, ∑ s : Sector L (n+1), unlike s i t) =
      Fintype.card (Sector L (n+1)) * (n+1) := by
    rw [Finset.sum_comm]
    dsimp only [L]
    simp only [sum_unlike_partners, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcount : (L-1)*k = Fintype.card (Sector L (n+1)) * (n+1) := by
    simp_rw [hc] at allPartners
    have he : univ.filter (fun t : Fin L => ¬ t=i) = univ.erase i := by ext; simp
    simpa [Finset.sum_ite,he] using allPartners
  change (∑ s : Sector L (n+1), ∑ t : Fin (L-1), unlike s _ _) = _
  rw [Finset.sum_comm]
  calc
    _ = ∑ _t : Fin (L-1), k := by
      apply Finset.sum_congr rfl
      intro t _
      apply unlike_distinct_pairs (M:=n+1) (i := ⟨t.val, by have := t.isLt; omega⟩)
        (j := ⟨t.val+1, by have := t.isLt; omega⟩) _ hij
      intro eq
      have := congrArg Fin.val eq
      simp at this
    _ = _ := by simpa using hcount

/-- The unnormalized expectation of the shifted Hamiltonian in the uniform
vector equals its squared norm times n(z−1), for every complex anisotropy z. -/
theorem halfFilling_shifted_uniform_expectation (n : ℕ) (z : ℂ) :
    (∑ s : Sector (2*n) n, (openXXZ z (fun _ => 1) s + ((2*n-1 : ℕ) : ℂ)*z/2)) =
      (Fintype.card (Sector (2*n) n) : ℂ) * n * (z-1) := by
  simp_rw [shifted_openXXZ_uniform]
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_domainWallCount_halfFilling, Nat.cast_mul]
  ring

private theorem shifted_sum_action {L M : ℕ} (d : ℝ) (v : Sector L M → ℂ) :
    (∑ s, (openXXZ (d : ℂ) v s + ((L-1 : ℕ):ℂ)*d/2*v s)) =
      ((d : ℂ)-1) * ∑ s, (domainWallCount s : ℂ)*v s := by
  classical
  have hh := real_openXXZ_hermitian d (fun _ => 1) v
  simp only [map_one,one_mul] at hh
  have act (s : Sector L M) : (starRingEnd ℂ) (openXXZ (d : ℂ) (fun _ => 1) s) =
      ((d : ℂ)-1) * (domainWallCount s : ℂ) - ((L-1 : ℕ):ℂ)*d/2 := by
    have h := congrArg (starRingEnd ℂ) (shifted_openXXZ_uniform s (d : ℂ))
    simp only [map_add, map_mul, map_sub, map_div₀, map_ofNat, map_natCast, map_one,
      Complex.conj_ofReal] at h
    linear_combination h
  rw [Finset.sum_add_distrib, ← hh, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [act]
  ring

open Filter in
open scoped Topology in
/-- Any real eigenvector branch of the shifted physical Hamiltonian, continuous at
one with equal amplitudes there, has energy derivative L/2 at one. -/
theorem hasDerivAt_shifted_uniform_eigenvalue (n : ℕ) (E : ℝ → ℝ)
    (v : ℝ → Sector (2*n) n → ℝ)
    (hv : ∀ s, ContinuousAt (fun d => v d s) 1) (hu : ∀ s, v 1 s = 1)
    (he : ∀ᶠ (d : ℝ) in 𝓝 1, ∀ s,
      openXXZ (d : ℂ) (fun t => (v d t : ℂ)) s +
        ((2*n-1 : ℕ):ℂ)*d/2*(v d s : ℂ) = (E d : ℂ)*v d s) :
    HasDerivAt E (n : ℝ) 1 := by
  classical
  let A (d : ℝ) := ∑ s, v d s
  let B (d : ℝ) := ∑ s, (domainWallCount s : ℝ) * v d s
  have ha : ContinuousAt A 1 := tendsto_finsetSum _ fun s _ => hv s
  have hb : ContinuousAt B 1 :=
    tendsto_finsetSum _ fun s _ => tendsto_const_nhds.mul (hv s)
  have hcard : 0 < Fintype.card (Sector (2*n) n) := by
    rw [sector_card]; exact Nat.choose_pos (by omega)
  have hA : A 1 = (Fintype.card (Sector (2*n) n) : ℝ) := by simp [A,hu]
  have hB : B 1 = (Fintype.card (Sector (2*n) n) : ℝ) * n := by
    simp only [B,hu,mul_one,← Nat.cast_sum,sum_domainWallCount_halfFilling,Nat.cast_mul]
  have hA0 : A 1 ≠ 0 := by rw [hA]; exact_mod_cast hcard.ne'
  have hprod : ∀ᶠ d in 𝓝 (1:ℝ), E d*A d = (d-1)*B d := by
    filter_upwards [he] with d hed
    have h := shifted_sum_action d (fun s => (v d s : ℂ))
    simp_rw [hed] at h
    rw [← Finset.mul_sum] at h
    dsimp [A,B]
    exact_mod_cast h
  have hE0 : E 1 = 0 := by
    have h := hprod.self_of_nhds
    rw [sub_self,zero_mul,mul_eq_zero] at h
    exact h.resolve_right hA0
  have hlim : ContinuousAt (fun d => B d/A d) 1 := hb.div ha hA0
  have hval : B 1/A 1 = n := by
    apply (div_eq_iff hA0).mpr
    rw [hB,hA,mul_comm]
  rw [hasDerivAt_iff_tendsto_slope, ← hval]
  apply (hlim.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have hn := ha.eventually_ne hA0
  filter_upwards [hprod.filter_mono nhdsWithin_le_nhds, hn.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with d hd hne hdone
  have hd1 : d ≠ 1 := hdone
  rw [slope_def_field,hE0,sub_zero]
  exact (div_eq_div_iff hne (sub_ne_zero.mpr hd1)).mpr (by linarith)

end XXZ
