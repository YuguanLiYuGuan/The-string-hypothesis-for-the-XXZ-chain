import StringsIX.GridIXCount

/-! Count all zeros over the real half-open interval, including possible
endpoint shifts. The outer labels bound every zero. Each inner label
produces a zero whose real part remains inside the interval. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}
variable {k : ℤ} {a d : ℝ}

def zeros (P : ℂ → ℂ) (σ n : ℝ) (U : Set ℂ) (a d : ℝ) :=
  {z | z ∈ U ∧ z.re ∈ Ioc a d ∧ equation P σ n z = 0}

def index (P : ℂ → ℂ) (n : ℝ) (z : ℂ) : ℤ := ⌊n * (P z).re - 1/2⌋

def ticks (n x y : ℝ) := Finset.Ioc ⌊n*x - 1/2⌋ ⌊n*y - 1/2⌋

theorem mem_ticks (hn : 0 < n) :
    k ∈ ticks n x y ↔ level n k ∈ Ioc x y := by
  simp only [ticks,Finset.mem_Ioc,Int.floor_lt,Int.le_floor,level,mem_Ioc,
    lt_div_iff₀ hn,div_le_iff₀ hn,mul_comm n,sub_lt_iff_lt_add,le_sub_iff_add_le]

theorem ticks_lower (n x y : ℝ) :
    n*(y-x) - 1 ≤ ((ticks n x y).card:ℝ) := by
  have h : ((⌊n*y-1/2⌋:ℤ):ℝ) - ⌊n*x-1/2⌋ ≤ ((ticks n x y).card:ℝ) := by
    unfold ticks
    rw [Int.card_Ioc]
    exact_mod_cast Int.self_le_toNat (⌊n*y-1/2⌋ - ⌊n*x-1/2⌋)
  linarith only [h,Int.floor_le (n*x-1/2),Int.lt_floor_add_one (n*y-1/2)]

theorem ticks_upper (hn : 0 < n) (hxy : x ≤ y) :
    ((ticks n x y).card:ℝ) ≤ n*(y-x) + 1 := by
  have hl : ⌊n*x-1/2⌋ ≤ ⌊n*y-1/2⌋ :=
    Int.floor_mono (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy hn.le) _)
  have h : ((ticks n x y).card:ℝ) = ((⌊n*y-1/2⌋:ℤ):ℝ) - ⌊n*x-1/2⌋ := by
    unfold ticks
    exact_mod_cast Int.card_Ioc_of_le _ _ hl
  linarith only [h,Int.floor_le (n*y-1/2),Int.lt_floor_add_one (n*x-1/2)]

theorem index_eq (hn : 0 < n) (hp : P z = (level n k:ℂ)) : index P n z = k := by
  rw [index,hp,ofReal_re,level_mul hn,add_sub_cancel_right,Int.floor_intCast]

theorem index_level (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hz : equation P σ n z = 0) : P z = (level n (index P n z):ℂ) := by
  obtain ⟨j,hj⟩ := (equation_iff hσ hn).mp hz
  rw [index_eq hn hj,hj]

theorem Bounds.real_upper (h : Bounds P U b M) (hx : (x:ℂ) ∈ U)
    (hy : (y:ℂ) ∈ U) (hxy : x ≤ y) :
    (P y).re - (P x).re ≤ M * (y - x) := by
  have hu := (Complex.re_le_norm _).trans (h.upper hx hy)
  rwa [sub_re,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hxy)] at hu

variable (h : Bounds P U b M) (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (had : a ≤ d) (hi : Slice U a d) (he : ∀ x ∈ Icc a d, |(P x).im| ≤ E)

include h hσ hn

theorem Bounds.index_inj : InjOn (index P n) (zeros P σ n U a d) := by
  intro z hz w hw hz'
  apply h.injective hz.1 hw.1
  exact (index_level hσ hn hz.2.2).trans
    ((congrArg (fun j => (level n j:ℂ)) hz').trans (index_level hσ hn hw.2.2).symm)

include had hi he

theorem Bounds.outer :
    MapsTo (index P n) (zeros P σ n U a d)
      (ticks n ((P a).re - M*(E/b)) ((P d).re + M*(E/b))) := by
  intro z hz
  have hx := Ioc_subset_Icc_self hz.2.1
  have ht := abs_le.mp (h.project hz.1 (hi _ hx)
    (index_level hσ hn hz.2.2) (he _ hx)).2
  have hl := h.real_strict (hi a ⟨le_rfl,had⟩) (hi _ hx) hz.2.1.1
  have hr := h.real_lower (hi _ hx) (hi d ⟨had,le_rfl⟩) hx.2
  have hp := mul_nonneg h.pos.le (sub_nonneg.mpr hx.2)
  exact (mem_ticks hn).mpr ⟨by linarith only [ht.1,hl],by linarith only [ht.2,hr,hp]⟩

theorem Bounds.inner (hr : E/b < R) (hd : ∀ x ∈ Icc a d, closedBall (x:ℂ) R ⊆ U) :
    (ticks n ((P a).re + M*(E/b)) ((P d).re - M*(E/b)) : Set ℤ) ⊆
      index P n '' zeros P σ n U a d := by
  intro k hk
  obtain ⟨hl,hu⟩ := (mem_ticks hn).mp hk
  have hm := h.pos.trans_le (h.le (hi a ⟨le_rfl,had⟩))
  have hE := (abs_nonneg _).trans (he a ⟨le_rfl,had⟩)
  have h₀ := mul_nonneg hm.le (div_nonneg hE h.pos.le)
  have hv : level n k ∈ Icc (P a).re (P d).re :=
    ⟨by linarith only [hl,h₀],by linarith only [hu,h₀]⟩
  obtain ⟨x,hx,hp⟩ := intermediate_value_Icc had (h.real_continuous hi) hv
  change (P x).re = level n k at hp
  have h₁ : E/b < x-a := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith only [hl,hp,h.real_upper (hi _ ⟨le_rfl,had⟩) (hi _ hx) hx.1]
  have h₂ : E/b ≤ d-x := by
    apply (mul_le_mul_iff_right₀ hm).mp
    linarith only [hu,hp,h.real_upper (hi _ hx) (hi _ ⟨had,le_rfl⟩) hx.2]
  obtain ⟨z,hz,hk',hn',hz',_⟩ := h.near hσ hn (k:=k) (x:=x) hp (he _ hx) hr (hd _ hx)
  have hb := (Complex.abs_re_le_norm _).trans hn'
  rw [sub_re,ofReal_re,abs_le] at hb
  exact ⟨z,⟨hz,⟨by linarith only [h₁,hb.1],by linarith only [h₂,hb.2]⟩,hz'⟩,index_eq hn hk'⟩

theorem Bounds.zeros_finite : (zeros P σ n U a d).Finite :=
  Set.Finite.of_injOn (h.outer hσ hn had hi he) (h.index_inj hσ hn)
    (Finset.finite_toSet _)

theorem Bounds.zeros_error (hr : E/b < R)
    (hd : ∀ x ∈ Icc a d, closedBall (x:ℂ) R ⊆ U) :
    |((zeros P σ n U a d).ncard:ℝ) / n - ((P d).re - (P a).re)| ≤
      2*M*(E/b) + 1/n := by
  have hf := h.zeros_finite hσ hn had hi he
  have hl := ncard_le_ncard (h.inner hσ hn had hi he hr hd) (hf.image _)
  rw [ncard_coe_finset] at hl
  have hl' := hl.trans (ncard_image_le hf)
  have hu := ncard_le_ncard_of_injOn _ (h.outer hσ hn had hi he) (h.index_inj hσ hn)
    (Finset.finite_toSet _)
  rw [ncard_coe_finset] at hu
  have hm := h.pos.trans_le (h.le (hi a ⟨le_rfl,had⟩))
  have hE := (abs_nonneg _).trans (he a ⟨le_rfl,had⟩)
  have h₀ := mul_nonneg hm.le (div_nonneg hE h.pos.le)
  have ha := h.real_lower (hi _ ⟨le_rfl,had⟩) (hi _ ⟨had,le_rfl⟩) had
  have hp := mul_nonneg h.pos.le (sub_nonneg.mpr had)
  have hm' : (P a).re - M*(E/b) ≤ (P d).re + M*(E/b) := by linarith only [ha,hp,h₀]
  have hu' := (Nat.cast_le.mpr hu).trans (ticks_upper hn hm')
  have ht := (ticks_lower _ _ _).trans (Nat.cast_le.mpr hl')
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hn]
    linarith only [ht,div_mul_cancel₀ (1:ℝ) hn.ne']
  rw [sub_le_iff_le_add,div_le_iff₀ hn]
  linarith only [hu',div_mul_cancel₀ (1:ℝ) hn.ne']

#print axioms XXZ.StringsIX.GridIX.mem_ticks
#print axioms XXZ.StringsIX.GridIX.ticks_lower
#print axioms XXZ.StringsIX.GridIX.ticks_upper
#print axioms XXZ.StringsIX.GridIX.index_eq
#print axioms XXZ.StringsIX.GridIX.index_level
#print axioms XXZ.StringsIX.GridIX.Bounds.real_upper
#print axioms XXZ.StringsIX.GridIX.Bounds.index_inj
#print axioms XXZ.StringsIX.GridIX.Bounds.outer
#print axioms XXZ.StringsIX.GridIX.Bounds.inner
#print axioms XXZ.StringsIX.GridIX.Bounds.zeros_finite
#print axioms XXZ.StringsIX.GridIX.Bounds.zeros_error
end XXZ.StringsIX.GridIX
end
