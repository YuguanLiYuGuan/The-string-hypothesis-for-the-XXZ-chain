import XXZ.PhaseFourFluxRead

/-! Relate an increasing extraction of true determinant windows to
the finite sum (15). None of the constants in the final bound depend
on the number of retained species or the fixed compact interval. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {α C : ℝ} {k : ℕ} {R : ℕ → DetRow} {τ : ℕ → Measure ℝ}
  {Y : ℕ → ℕ → Finset ℝ}
open scoped BigOperators

open Finset
variable {q b p a : ℕ → ℕ} {x : ∀ i, Fin (q i) → ℝ}
  {w : ∀ i, Window (n i) (q i) (b i) (p i) (a i)}
  {κ : Type*} [Fintype κ] {d A B M₁ : ℝ} {P : ℕ}

def Fits (k : ℕ) (R : ℕ → DetRow) (w : ∀ i, Window (n i) (q i) (b i) (p i) (a i))
    (Y : ℕ → ℕ → Finset ℝ) (x : ∀ i, Fin (q i) → ℝ) (κ : Type*) [Fintype κ]
    (α d B M₁ : ℝ) (P : ℕ) (j : ℕ) (ε : ℝ) (i : ℕ) : Prop :=
  ∃ (c : (w i).Chain) (r : Layout c k R (fun j => Y j i)) (β : ℝ),
    r.x = x i ∧ (∀ u, 4*(c.rank u:ℝ)+3 ≤ B) ∧
    (∃ label : Fin (q i) → κ, Spaced univ label (x i) (2*n i/d)) ∧
    r.Tails β P ∧ Nonempty (r.Sample κ d M₁ α j ε) ∧ r.Readings P α j ε ∧
    ∀ t, ∃ y ψ, 0 ≤ y ∧ detX y ψ = (w i).r t

theorem budget_limit {b : ℕ → ℕ} {D β ε : ℝ}
    (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun i => (b i:ℝ)/n i) atTop (𝓝 β)) (he : 0 < ε) :
    ∀ᶠ i in atTop,
      (5*D*n i*b i+2*n i)/(n i:ℝ)^2 ≤ 5*D*β + ε := by
  have hz : Tendsto (fun i => 2/(n i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have ht := (hb.const_mul (5*D)).add hz
  filter_upwards [hn.eventually (eventually_gt_atTop 0), ht.eventually_lt_const
    (show 5*D*β+0 < 5*D*β+ε by linarith)] with i hi hh
  refine le_trans (le_of_eq ?_) hh.le
  field_simp

theorem Rows.priced (h : Rows l M C k n (ordinaryRow α) Y τ) (hk : 0 < k)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (hn : Tendsto n atTop atTop) (hd : 0 < d)
    (hf : ∀ j ε, 0 < ε → ∀ᶠ i in atTop, Fits k (ordinaryRow α) w Y x κ α d B M₁ P j ε i)
    {β : ℝ} (hb : Tendsto (fun i => (b i:ℝ)/n i) atTop (𝓝 β)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, ∃ c : (w i).Chain,
      c.Priced B (5*omittedBound C) β ((n i:ℝ)*ε) (windowIntegral α (ordinaryRow α) τ) := by
  have hu : ∀ᶠ i in atTop, Indexed n k (ordinaryRow α) Y x i := by
    filter_upwards [hf 0 1 one_pos] with i hi
    obtain ⟨c,r,_,hr,_⟩ := hi
    exact ⟨_,_,_,w i,c,r,hr⟩
  have hc := h.centers hk hu
  have ht : 0 < ε/12 := by positivity
  obtain ⟨j,hp,hv⟩ := ((prices κ hd M₁ P ht).and (h.compare α he)).exists
  filter_upwards [budget_of_centers hc hα hC hρ κ hd P hn,hn.eventually (eventually_ge_atTop 1),
    hv,hn.eventually hp,hf j _ ht,budget_limit (D:=omittedBound C) hn hb he,
    (tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop (1/ε))]
    with i hU hi hV hP hF hB hei
  obtain ⟨c,r,t,hr,hk',⟨label,hy⟩,ht',⟨s⟩,h₁,h₂⟩ := hF
  have hn' : 0 < (n i:ℝ) := by exact_mod_cast hi
  have hq : q i ≤ n i := by have := (w i).count;omega
  have hQ := hU label (b i) (w i).r hq hy h₂
  rw [←hr] at hQ
  have hA := h₁.atWindow s hP hi hd ht.le
  rw [mul_div_cancel₀ _ (by norm_num : (12:ℝ) ≠ 0)] at hA
  have hz : 1 ≤ (n i:ℝ)*ε := (div_le_iff₀ he).mp hei
  refine ⟨c,r.A α j,r.U t,r.D t,r.shift α j,hA.control (ht'.omit hi hz),?_,?_,?_,hk'⟩
  · intro u e
    exact (hA.move u e).trans (by linarith only [hz])
  · rw [mul_div_cancel_left₀ _ hn'.ne']
    exact (div_le_div_of_nonneg_right (ht'.total hi hQ) (sq_nonneg _)).trans hB
  · rw [r.evaluate α hi j,mul_div_cancel_left₀ _ hn'.ne']
    exact hV.le


end XXZ.Step70.Volume.Slice
end
