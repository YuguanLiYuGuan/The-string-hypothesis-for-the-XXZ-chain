import AFZBase
import AFYInv
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace EndChart
variable {s c : ℂ → ℂ} {E : Set ℝ} {Y : EndChart s c E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {N : ℕ → ℕ} {a : ℂ} {g : ∀ n, Ω n → ℂ → ℂ}

/-- Choose the same pole order, exponential bound and radius for all factors. -/
abbrev Sizes := ℕ × ℝ × ℝ
def sizes : Filter Sizes := atTop ×ˢ (atTop ×ˢ 𝓝[>] 0)
instance : NeBot sizes := by unfold sizes; infer_instance

theorem size_spec (m : ℕ) (C : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ q in sizes, m ≤ q.1 ∧ C ≤ q.2.1 ∧ 0 < q.2.2 ∧ q.2.2 ≤ R :=
  (eventually_ge_atTop m).prod_mk ((eventually_ge_atTop C).prod_mk
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iic_mem_nhds hR))))

def wt (Y : EndChart s c E) (q : Sizes) (N : ℕ) (x : ℝ) :=
  (Y.y x : ℂ)^q.1 * (Y.scale (Y.y x))^N

def valid (Y : EndChart s c E) (R x : ℝ) : Prop :=
  x ∉ E ∧ 0 < |Y.y x| ∧ |Y.y x| ≤ R

theorem wt_ne (q : Sizes) (n : ℕ) {x R : ℝ} (hx : Y.valid R x) :
    Y.wt q n x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (abs_pos.mp hx.2.1)))
    (pow_ne_zero _ (Y.scale_ne x hx.1))

def Upper (Y : EndChart s c E) (N : ℕ → ℕ) (g : ∀ n, Ω n → ℂ → ℂ) (a : ℂ) (q : Sizes) :=
  ∀ n, 0 < N n → ∀ i, ∃ A : ℂ → ℂ, DiscBound (N n) q.2.1 q.2.2 A ∧
    ∀ x : ℝ, Y.valid q.2.2 x → A (Y.y x) = Y.wt q (N n) x * g n i (x+a)

theorem upper (h : Cap Y N g a) : ∀ᶠ q in sizes, Y.Upper N g a q := by
  obtain ⟨m,C,R,_,hR,h⟩ := h
  filter_upwards [size_spec m C (lt_min hR zero_lt_one)] with q hq
  obtain ⟨hm,hC,_,hR'⟩ := hq
  obtain ⟨hr,h1⟩ := le_min_iff.mp hR'
  intro n hn i
  obtain ⟨A,ha,he⟩ := h n hn i
  refine ⟨fun z => z^(q.1-m)*A z, ⟨fun z hz =>
    (analyticAt_id.pow _).mul (ha.1 z (closedBall_subset_closedBall hr hz)), ?_⟩, ?_⟩
  · intro z hz
    rw [norm_mul, norm_pow]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z)
      ((show ‖z‖ ≤ q.2.2 by simpa using hz).trans h1))) ?_
    exact (ha.2 _ (closedBall_subset_closedBall hr hz)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (by positivity)))
  · intro x hx
    dsimp only
    rw [he x hx.1 hx.2.1 (hx.2.2.trans hr)]
    unfold wt
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]

def Lower (Y : EndChart s c E) (P : ∀ n, Measure (Ω n)) (N : ℕ → ℕ)
    (g : ∀ n, Ω n → ℂ → ℂ) (a : ℂ) (q : Sizes) : Prop :=
  ∀ u v : ℝ, u < v → (∀ x ∈ Icc u v, Y.valid q.2.2 x) →
    ∀ᶠ p : Sigma Ω in likely P, ∀ x ∈ Icc u v,
      Real.exp (-(q.2.1 * N p.1)) ≤ ‖Y.wt q (N p.1) x * g p.1 p.2 (x+a)‖

def Good (Y : EndChart s c E) (P : ∀ n, Measure (Ω n)) (N : ℕ → ℕ)
    (g : ∀ n, Ω n → ℂ → ℂ) (a : ℂ) :=
  Cap Y N g a ∧ ∀ᶠ q in sizes, Y.Lower P N g a q


theorem size_shrink :
    Tendsto (fun q : Sizes => (q.1,(q.2.1-1)/3,q.2.2)) sizes sizes := by
  unfold sizes
  exact tendsto_fst.prodMk ((tendsto_atTop_mono (f := fun q : Sizes => (q.2.1-1)/3)
    (fun _ => le_rfl) (tendsto_atTop.2 fun b => by
      filter_upwards [size_spec 0 (3*b+1) zero_lt_one] with q h
      linarith [h.2.1])).prodMk (tendsto_snd.comp tendsto_snd))

theorem tendN (P : ∀ n, Measure (Ω n)) (hN : Tendsto N atTop atTop) :
    Tendsto (fun p : Sigma Ω => N p.1) (likely P) atTop :=
  tendsto_natCast_atTop_iff.mp (Pairs.tendsto_fst_likely P
    (N := fun n => (N n:ℝ)) (tendsto_natCast_atTop_atTop.comp hN))

theorem Upper.bound {q : Sizes} (h : Y.Upper N g a q) (n : ℕ) (hn : 0 < N n)
    (i : Ω n) (x : ℝ) (hx : Y.valid q.2.2 x) :
    ‖Y.wt q (N n) x * g n i (x+a)‖ ≤ Real.exp (q.2.1 * N n) := by
  obtain ⟨A,ha,he⟩ := h n hn i
  rw [← he _ hx]
  exact ha.2 _ (by simpa using hx.2.2)

#print axioms upper
end EndChart

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
