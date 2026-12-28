import XXZ.PhaseFourGAngleLogDistance

/-! Step 70, step70_det.md §4.2. Finite-size counting before (11).
The finite label can contain the string type and the member number.
Members with different labels need no mutual spacing. -/
noncomputable section
open Real
namespace XXZ.Step70.Angles

variable {ι κ : Type*} {I : Finset ι} {label : ι → κ} {x c : ι → ℝ}
    {n K d : ℝ}

def Spaced (I : Finset ι) (label : ι → κ) (x : ι → ℝ) (K : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, label i = label j → i ≠ j → 1 ≤ K*|x i-x j|

theorem Spaced.of_centers (hn : 0 < n) (hd : 0 < d)
    (h : ∀ i ∈ I, ∀ j ∈ I, label i = label j → i ≠ j → d ≤ n*|c i-c j|)
    (he : ∀ i ∈ I, n*|x i-c i| ≤ d/4) : Spaced I label x (2*n/d) := by
  intro i hi j hj hL hne
  have h₁ := abs_sub_le (c i) (x i) (c j)
  rw [abs_sub_comm (c i) (x i)] at h₁
  have h₂ := abs_sub_le (x i) (x j) (c j)
  have ha := mul_le_mul_of_nonneg_left h₁ hn.le
  have hb := mul_le_mul_of_nonneg_left h₂ hn.le
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith [h i hi j hj hL hne,he i hi,he j hj]

theorem Spaced.subset (h : Spaced I label x K) {J : Finset ι} (hJ : J ⊆ I) :
    Spaced J label x K :=
  fun i hi j hj => h i (hJ hi) j (hJ hj)

variable [Fintype κ]

theorem Spaced.count (h : Spaced I label x K) (hK : 0 ≤ K) {a r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ i ∈ I, |x i-a| ≤ r) :
    (I.card:ℝ) ≤ (Fintype.card κ:ℝ)*(2*K*r+1) := by
  classical
  let y := fun i => K*(x i - a + r)
  have hy (i : ι) (hi : i ∈ I) : 0 ≤ y i ∧ y i ≤ 2*K*r := by
    have hh := abs_le.mp (hx i hi)
    refine ⟨mul_nonneg hK (by linarith),?_⟩
    exact (mul_le_mul_of_nonneg_left (show x i - a + r ≤ 2*r by linarith) hK).trans_eq
      (by ring)
  let f := fun i => (label i,⌊y i⌋₊)
  have hc : I.card ≤ (Finset.univ ×ˢ Finset.range (⌊2*K*r⌋₊+1) : Finset (κ × ℕ)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.floor_mono (hy i hi).2))⟩
    intro i hi j hj hf
    have hl : label i = label j := congrArg Prod.fst hf
    have hf' : ⌊y i⌋₊ = ⌊y j⌋₊ := congrArg Prod.snd hf
    have h1 := Nat.lt_floor_add_one (y i)
    have h2 := Nat.lt_floor_add_one (y j)
    have h3 := Nat.floor_le (hy i hi).1
    have h4 := Nat.floor_le (hy j hj).1
    rw [hf'] at h1 h3
    by_contra hne
    have hg := h i hi j hj hl hne
    have he : K*|x i-x j| = |y i-y j| := by
      rw [show y i-y j = K*(x i-x j) by unfold y; ring,abs_mul,abs_of_nonneg hK]
    rw [he] at hg
    exact (not_lt.mpr hg) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  rw [Finset.card_product,Finset.card_univ,Finset.card_range] at hc
  have hh : (I.card:ℝ) ≤ Fintype.card κ * ((⌊2*K*r⌋₊:ℝ)+1) := by exact_mod_cast hc
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2*K*r)) 1) (Nat.cast_nonneg _))

def rootRadius (x θ : ι → ℝ) (a ψ : ℝ) (i : ι) :=
  √‖detX (x i) (θ i) - detX a ψ‖

theorem rootRadius_lower (hx : ∀ i ∈ I, 0 ≤ x i) {a : ℝ} (ha : 0 ≤ a)
    (θ : ι → ℝ) (ψ : ℝ) {i : ι} (hi : i ∈ I) :
    |x i-a| ≤ 2*rootRadius x θ a ψ i := by
  have h := (detX_dist (hx i hi) ha (θ i) ψ).1
  unfold rootRadius
  nlinarith [sq_sqrt (norm_nonneg (detX (x i) (θ i) - detX a ψ)),
    sqrt_nonneg ‖detX (x i) (θ i) - detX a ψ‖,abs_nonneg (x i-a)]

theorem Spaced.count_roots (h : Spaced I label x K) (hK : 0 ≤ K)
    (hx : ∀ i ∈ I, 0 ≤ x i) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (θ : ι → ℝ) (ψ : ℝ) :
    ((I.filter fun i => rootRadius x θ a ψ i < r).card:ℝ) ≤
      (Fintype.card κ:ℝ)*(4*K*r+1) := by
  have he : 4*K*r = 2*K*(2*r) := by ring
  rw [he]
  refine (h.subset (Finset.filter_subset _ _)).count (a:=a) hK (by positivity) ?_
  intro i hi
  obtain ⟨hi,hlt⟩ := Finset.mem_filter.mp hi
  exact (rootRadius_lower hx ha θ ψ hi).trans (by linarith)

end XXZ.Step70.Angles
