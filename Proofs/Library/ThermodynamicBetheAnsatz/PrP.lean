import AnnalsGibbs.ClaudeTBAGapD
import AnnalsGibbs.ClaudeTBAProb
import AnnalsGibbs.ClaudeTBAThmA

/-!
(3.15) for Δ < 1, along deterministic sequences of samples.  The input is (3.15) in measure for the product of the
sampling law and area, for the lengths D_r = u_r + v_r of all rows and i = 0.  Translations w → w + 2iη and w → w + 2πi give
the limits for every segment (i, i + D_r), at almost every point.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

/-! ### Translations of the fused sum -/

theorem Fu_shift (h Q : ℕ → ℂ) (i a b : ℕ) :
    Fu h Q (a+i) (b+i) = Fu (fun l => h (l+i)) (fun l => Q (l+i)) a b := by
  unfold Fu
  rw [← Finset.sum_Ico_add' (Yr h Q) a b i]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  unfold Yr
  rw [Nat.add_right_comm l i 1]

theorem Fu_mul (h Q : ℕ → ℂ) (k : ℂ) (i j : ℕ) : Fu (fun l => k * h l) Q i j = k * Fu h Q i j := by
  have e : ∑ l ∈ Finset.Ico i j, Yr (fun l => k * h l) Q l = k * ∑ l ∈ Finset.Ico i j, Yr h Q l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_div_assoc k (h l) _
  unfold Fu
  rw [e]; ring

theorem Fu_sign (h Q : ℕ → ℂ) {ς : ℂ} (hς : ς * ς = 1) (i j : ℕ) : Fu h (fun l => ς * Q l) i j = Fu h Q i j := by
  unfold Fu Yr
  rw [show ς * Q i * (ς * Q j) = Q i * Q j by linear_combination (Q i * Q j) * hς]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [show ς * Q l * (ς * Q (l+1)) = Q l * Q (l+1) by linear_combination (Q l * Q (l+1)) * hς]

/-- The two properties of the edge factors: h_{l+i}(w) = k_i(w) h_l(w + 2iη), and h_l(w + 2πi) = ςh_l(w) with |ς| = 1. -/
structure EdgeP (t : ℝ) (e k : ℕ → ℂ → ℂ) : Prop where
  tr : ∀ i l w, e (l+i) w = k i w * e l (w + (2 * i * t : ℝ) * Complex.I)
  per : ∃ ς : ℂ, ‖ς‖ = 1 ∧ ∀ l w, e l (w + (2 * π : ℝ) * Complex.I) = ς * e l w

section Shift
variable {t : ℝ} {e k : ℕ → ℂ → ℂ} {Q : ℂ → ℂ}

theorem fused_tr (he : EdgeP t e k) (i a b : ℕ) (w : ℂ) :
    fused e Q t (a+i) (b+i) w = k i w * fused e Q t a b (w + (2 * i * t : ℝ) * Complex.I) := by
  unfold fused
  rw [Fu_shift, ← Fu_mul]
  simp only [he.tr]
  congr 1
  funext l
  congr 1
  push_cast; ring

theorem fused_per (he : EdgeP t e k) (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (i j : ℕ) (w : ℂ) :
    ‖fused e Q t i j (w + (2 * π : ℝ) * Complex.I)‖ = ‖fused e Q t i j w‖ := by
  obtain ⟨ς, h1, h2⟩ := he.per
  obtain ⟨ς', h3, h4⟩ := hQ
  unfold fused
  have e1 : (fun l : ℕ => Q (w + (2 * π : ℝ) * Complex.I + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) =
      fun l : ℕ => ς' * Q (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := by
    funext l; rw [← h4]; congr 1; ring
  rw [e1, Fu_sign _ _ h3]
  simp only [h2]
  rw [Fu_mul, norm_mul, h1, one_mul]

theorem fused_zper (he : EdgeP t e k) (hQ : ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q (w + (2 * π : ℝ) * Complex.I) = ς * Q w) (i j : ℕ) (w : ℂ) (m : ℤ) :
    ‖fused e Q t i j (w + m * ((2 * π : ℝ) * Complex.I))‖ = ‖fused e Q t i j w‖ :=
  (Function.Periodic.int_mul (f := fun w => ‖fused e Q t i j w‖) (c := ((2 * π : ℝ) : ℂ) * Complex.I) (fused_per he hQ i j) m) w

end Shift

/-! ### (3.15) in measure -/

variable {α : ℝ}

/-- The spectral parameter w = ζ - Dη with ζ = x + i(φ_D + y), D = D_r, η = iπα. -/
def wP (α : ℝ) (r : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) + ((phD α r + p.2 : ℝ) : ℂ) * Complex.I) - (((row α r).u + (row α r).v : ℕ) : ℂ) * ((π * α : ℝ) * Complex.I)

/-- H_l = log|𝗌(u_l)| with u_l = w/2 + lη. -/
def edgeH (α : ℝ) (l : ℕ) (w : ℂ) : ℝ := Real.log ‖Complex.sinh (w / 2 + l * ((π * α : ℝ) * Complex.I))‖

theorem log_sinh (x θ : ℝ) : Real.log ‖Complex.sinh ((x + θ * Complex.I) / 2)‖ = UCirc ((θ : ℝ) : Circ) x := by
  have h1 : ‖Complex.sinh ((x + θ * Complex.I) / 2)‖ = ‖Complex.sin ((((-θ : ℝ) : ℂ) + x * Complex.I) / 2)‖ := by
    have h2 := Complex.sin_mul_I ((x + θ * Complex.I) / 2)
    have h3 : (x + θ * Complex.I) / 2 * Complex.I = (((-θ : ℝ) : ℂ) + x * Complex.I) / 2 := by
      push_cast; linear_combination (θ / 2 : ℂ) * Complex.I_sq
    rw [h3] at h2
    rw [h2, norm_mul, Complex.norm_I, mul_one]
  rw [h1, UCirc_coe, USin_eq, ← Real.cos_neg, ← USin_eq]
  rfl

theorem log_sinh_Th (x s : ℝ) : Real.log ‖Complex.sinh ((x + (π + s : ℝ) * Complex.I) / 2)‖ = Th x s := by
  rw [log_sinh, Th_eq]

/-- The height of w = ζ - Dη is that of the edge 0, and the height of w + 2iη for the segment (i, i+D). -/
theorem wP_eq (α : ℝ) (r i : ℕ) (n : ℤ) {x y s : ℝ} (h : s + 2 * i * (π*α) = y + (row α r).σ * π * (row α r).d + n * (2*π)) :
    ∃ m : ℤ, wL (x, π + s) + (2 * i * (π*α) : ℝ) * Complex.I = wP α r (x, y) + m * ((2 * π : ℝ) * Complex.I) := by
  obtain ⟨m, hm⟩ := phD_int α r
  refine ⟨1 - m + n, ?_⟩
  have h1 : ((row α r).u + (row α r).v) * (π * α) = π * (1 - (row α r).σ * (row α r).d) - m * π := by rw [← hm]; unfold phD; ring
  have h2 : π + s + 2 * i * (π*α) = (m * π + y - ((row α r).u + (row α r).v) * (π * α)) + ((1 - m + n : ℤ) : ℝ) * (2 * π) := by
    rw [h1]; push_cast; linear_combination h
  unfold wP wL
  rw [hm]
  have h3 := congrArg (fun u : ℝ => (u : ℂ) * Complex.I) h2
  push_cast at h3 ⊢
  linear_combination h3

theorem edgeH_zero (α : ℝ) (r : ℕ) (x y : ℝ) : edgeH α 0 (wP α r (x, y)) = Th x (y + (row α r).σ * π * (row α r).d) := by
  obtain ⟨m, hm⟩ := phD_int α r
  have h1 : ((row α r).u + (row α r).v) * (π * α) = π * (1 - (row α r).σ * (row α r).d) - m * π := by rw [← hm]; unfold phD; ring
  rw [← Th_per x _ (m - 1), ← log_sinh_Th]
  unfold edgeH wP
  congr 3
  rw [Nat.cast_zero, zero_mul, add_zero, hm]
  congr 1
  have h3 := congrArg (fun u : ℝ => (u : ℂ) * Complex.I) h1
  push_cast at h3 ⊢
  linear_combination -h3

theorem edgeH_D (α : ℝ) (r : ℕ) (x y : ℝ) : edgeH α ((row α r).u + (row α r).v) (wP α r (x, y)) =
    Th x (y - (row α r).σ * π * (row α r).d) := by
  rw [← log_sinh_Th]
  unfold edgeH wP
  congr 3
  have h1 : phD α r + ((row α r).u + (row α r).v) * (π * α) = π * (1 - (row α r).σ * (row α r).d) := by unfold phD; ring
  have h3 := congrArg (fun u : ℝ => (u : ℂ) * Complex.I) h1
  push_cast at h3 ⊢
  linear_combination (1/2) * h3

/-- The points of K at which (3.15) fails at length L for the dimension D = D_r, with tolerance ε: with A = F_{0D} and
B = F_{1,D+1} at w = ζ - Dη, one of A, B vanishes, or (rL)⁻¹ log|A| differs from H_0 + I_D(x,y) by at least ε, or
(rL)⁻¹ log|B| differs from H_D - I_D(x,y) by at least ε. -/
def FailP (α : ℝ) (I : ℕ → ℝ → ℝ → ℝ) (N : ℝ) (F : ℕ → ℕ → ℂ → ℂ) (r : ℕ) (K : Set (ℝ × ℝ)) (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ K ∧ ¬ ((F 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0 ∧
      |lg N (F 0 ((row α r).u + (row α r).v) (wP α r p)) - (edgeH α 0 (wP α r p) + I r p.1 p.2)| < ε) ∧
    (F 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0 ∧
      |lg N (F 1 ((row α r).u + (row α r).v + 1) (wP α r p)) -
        (edgeH α ((row α r).u + (row α r).v) (wP α r p) - I r p.1 p.2)| < ε))}

/-- (3.15) in measure for the product of the law and area, for every dimension D_r, r ≥ 1, on every compact subset of the
strip |y| < πc_r. -/
def LimitABp (Λ : ℕ∞) (α : ℝ) (I : ℕ → ℝ → ℝ → ℝ) {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) (N : ℕ → ℝ)
    (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ p ∈ K, |p.2| < π * (row α r).c) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L => ∫⁻ ω, volume (FailP α I (N L) (F L ω) r K ε) ∂P L) atTop (𝓝 0)

/-! ### Limits along a sequence -/

section Seq
variable {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {t : ℝ}

theorem lg_norm {N : ℝ} {U V : ℂ} (h : ‖U‖ = ‖V‖) : lg N U = lg N V := by unfold lg; rw [h]

/-- Along a sequence for which (3.15) holds at almost every point of the strips and the potentials converge almost everywhere,
the limits `PtL` hold at almost every point. -/
theorem ptL_ae {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ x y, |y| < π * (row α r).c → I r x y = JD α H r x y)
    {N κ : ℕ → ℝ} (hN : Tendsto N atTop atTop) {e k : ℕ → ℕ → ℂ → ℂ} (he : ∀ L, EdgeP (π*α) (e L) (k L))
    (hE : ∀ l : ℕ, ∀ᵐ p : ℝ × ℝ, (∀ L, e L l (wL p) ≠ 0) ∧
      Tendsto (fun L => lg (N L) (e L l (wL p))) atTop (𝓝 (Th p.1 (p.2 - π + 2 * l * (π*α)))))
    (hk : ∀ i : ℕ, ∀ᵐ p : ℝ × ℝ, (∀ L, k L i (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (k L i (wL p))) atTop (𝓝 0))
    {Q : ℕ → ℂ → ℂ} {Vk : ℕ → ℝ → ℝ → ℝ} {V₀ : ℝ → ℝ → ℝ}
    (hQ : ∀ L, ∀ᵐ p : ℝ × ℝ, Q L (wL p) ≠ 0 ∧ lg (N L) (Q L (wL p)) = Vk L p.1 p.2 + κ L)
    (hQp : ∀ L, ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q L (w + (2 * π : ℝ) * Complex.I) = ς * Q L w)
    (hV : ∀ᵐ p : ℝ × ℝ, Tendsto (fun L => Vk L p.1 p.2) atTop (𝓝 (V₀ p.1 p.2)))
    (hF : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c →
      ((∀ᶠ L in atTop, fused (e L) (Q L) (π*α) 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (fused (e L) (Q L) (π*α) 0 ((row α r).u + (row α r).v) (wP α r p))) atTop
          (𝓝 (edgeH α 0 (wP α r p) + I r p.1 p.2))) ∧
      ((∀ᶠ L in atTop, fused (e L) (Q L) (π*α) 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (fused (e L) (Q L) (π*α) 1 ((row α r).u + (row α r).v + 1) (wP α r p))) atTop
          (𝓝 (edgeH α ((row α r).u + (row α r).v) (wP α r p) - I r p.1 p.2)))) :
    ∀ᵐ p : ℝ × ℝ, PtL α H Λ (fun s => V₀ p.1 (π + s)) p.1 p.2 N κ (fun L l => e L l (wL (p.1, π + p.2)))
      (fun L l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) := by
  have sh : ∀ {P : ℝ × ℝ → Prop} (c : ℝ), (∀ᵐ p : ℝ × ℝ, P p) → ∀ᵐ p : ℝ × ℝ, P (p.1, p.2 + c) := fun c h =>
    Lim.ae_shift (mX := (volume : Measure ℝ)) h c
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ l : ℕ, (∀ L, e L l (wL (p.1, p.2 + π)) ≠ 0) ∧
      Tendsto (fun L => lg (N L) (e L l (wL (p.1, p.2 + π)))) atTop (𝓝 (Th p.1 (p.2 + π - π + 2 * l * (π*α)))) :=
    ae_all_iff.2 fun l => sh π (hE l)
  have h2 : ∀ᵐ p : ℝ × ℝ, ∀ i : ℕ, (∀ L, k L i (wL (p.1, p.2 + π)) ≠ 0) ∧
      Tendsto (fun L => lg (N L) (k L i (wL (p.1, p.2 + π)))) atTop (𝓝 0) := ae_all_iff.2 fun i => sh π (hk i)
  have h3 : ∀ᵐ p : ℝ × ℝ, ∀ l L : ℕ, Q L (wL (p.1, p.2 + (π + (2*(l:ℝ) - 1) * (π*α)))) ≠ 0 ∧
      lg (N L) (Q L (wL (p.1, p.2 + (π + (2*(l:ℝ) - 1) * (π*α))))) = Vk L p.1 (p.2 + (π + (2*(l:ℝ) - 1) * (π*α))) + κ L :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun L => sh _ (hQ L)
  have h4 : ∀ᵐ p : ℝ × ℝ, ∀ l : ℕ, Tendsto (fun L => Vk L p.1 (p.2 + (π + (2*(l:ℝ) - 1) * (π*α)))) atTop
      (𝓝 (V₀ p.1 (p.2 + (π + (2*(l:ℝ) - 1) * (π*α))))) := ae_all_iff.2 fun l => sh _ hV
  have h5 : ∀ᵐ p : ℝ × ℝ, ∀ (r i : ℕ) (n : ℤ), (1 ≤ r ∧ (r:ℕ∞) ≤ Λ) →
      (let q : ℝ × ℝ := (p.1, p.2 + (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)))
      |q.2| < π * (row α r).c →
      ((∀ᶠ L in atTop, fused (e L) (Q L) (π*α) 0 ((row α r).u + (row α r).v) (wP α r q) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (fused (e L) (Q L) (π*α) 0 ((row α r).u + (row α r).v) (wP α r q))) atTop
          (𝓝 (edgeH α 0 (wP α r q) + I r q.1 q.2))) ∧
      ((∀ᶠ L in atTop, fused (e L) (Q L) (π*α) 1 ((row α r).u + (row α r).v + 1) (wP α r q) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (fused (e L) (Q L) (π*α) 1 ((row α r).u + (row α r).v + 1) (wP α r q))) atTop
          (𝓝 (edgeH α ((row α r).u + (row α r).v) (wP α r q) - I r q.1 q.2)))) := by
    refine ae_all_iff.2 fun r => ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    by_cases hr : 1 ≤ r ∧ (r:ℕ∞) ≤ Λ
    · filter_upwards [sh (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) (hF r hr.1 hr.2)] with p hp _ using hp
    · exact ae_of_all _ fun p h => absurd h hr
  filter_upwards [h1, h2, h3, h4, h5] with p a1 a2 a3 a4 a5
  have e0 : p.2 + π = π + p.2 := add_comm _ _
  have eQ : ∀ l : ℕ, wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I = wL (p.1, p.2 + (π + (2*(l:ℝ) - 1) * (π*α))) := fun l => by
    rw [wL_add]; congr 2; ring
  have eV : ∀ l : ℕ, π + (p.2 + (2*(l:ℝ) - 1) * (π*α)) = p.2 + (π + (2*(l:ℝ) - 1) * (π*α)) := fun l => by ring
  refine ⟨⟨hN, fun L l => by rw [← e0]; exact (a1 l).1 L, fun L l => by rw [eQ]; exact (a3 l L).1, fun l => ?_, ?_⟩, fun l => ?_⟩
  · have := (a1 l).2
    rw [show p.2 + π - π + 2 * l * (π*α) = p.2 + 2 * l * (π*α) by ring, e0] at this
    exact this
  rotate_left
  · beta_reduce
    rw [eV]
    refine (a4 l).congr fun L => ?_
    rw [eQ, (a3 l L).2]; ring
  · intro r hr hr' i n y hy hs
    obtain rfl : p.2 + (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) = y := by linear_combination hs
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := a5 r i n ⟨hr, hr'⟩ hy
    generalize p.2 + (2 * i * (π*α) - (row α r).σ * π * (row α r).d - n * (2*π)) = y at *
    rw [edgeH_zero, hI r hr hr' _ _ hy] at b2
    rw [edgeH_D, hI r hr hr' _ _ hy] at b4
    obtain ⟨m, hm⟩ := wP_eq α r i n hs
    have key : ∀ (a c : ℕ) (L : ℕ), ‖Fu (fun l => e L l (wL (p.1, π + p.2)))
        (fun l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) (a+i) (c+i)‖ =
        ‖k L i (wL (p.1, π + p.2)) * fused (e L) (Q L) (π*α) a c (wP α r (p.1, y))‖ := fun a c L => by
      have c1 := fused_tr (Q := Q L) (he L) i a c (wL (p.1, π + p.2))
      rw [hm] at c1
      change ‖fused (e L) (Q L) (π*α) (a+i) (c+i) (wL (p.1, π + p.2))‖ = _
      rw [c1, norm_mul, norm_mul, fused_zper (he L) (hQp L)]
    have k1 := a2 i
    rw [e0] at k1
    have fin : ∀ (a c : ℕ) (ℓ : ℝ), (∀ᶠ L in atTop, fused (e L) (Q L) (π*α) a c (wP α r (p.1, y)) ≠ 0) →
        Tendsto (fun L => lg (N L) (fused (e L) (Q L) (π*α) a c (wP α r (p.1, y)))) atTop (𝓝 ℓ) →
        (∀ᶠ L in atTop, Fu (fun l => e L l (wL (p.1, π + p.2)))
          (fun l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) (a+i) (c+i) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (Fu (fun l => e L l (wL (p.1, π + p.2)))
          (fun l => Q L (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I)) (a+i) (c+i))) atTop (𝓝 ℓ) := by
      intro a c ℓ g1 g2
      refine ⟨g1.mono fun L hL => ?_, ?_⟩
      · rw [← norm_ne_zero_iff, key, norm_ne_zero_iff]; exact mul_ne_zero (k1.1 L) hL
      · have g3 := k1.2.add g2
        rw [zero_add] at g3
        refine g3.congr' (g1.mono fun L hL => ?_)
        exact ((lg_norm (key a c L)).trans (lg_mul (k1.1 L) hL)).symm
    have f1 := fin 0 ((row α r).u + (row α r).v) _ b1 b2
    have f2 := fin 1 ((row α r).u + (row α r).v + 1) _ b3 b4
    rw [Nat.zero_add, Nat.add_comm _ i] at f1
    rw [Nat.add_comm 1 i, show (row α r).u + (row α r).v + 1 + i = i + ((row α r).u + (row α r).v) + 1 by omega] at f2
    exact ⟨f1, f2⟩

end Seq

/-! ### From convergence in measure to sequences of samples -/

section Main
variable {Λ : ℕ∞} {H : ℕ → ℝ → ℝ} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)]
  (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]

/-- Let events B_L be excluded along every sequence of samples whose potentials converge almost everywhere and which has the
limits `PtL` at almost every point.  Then P_L(B_L) → 0 under (3.15) in measure.  Further quantities aux_i(L,ω) with means tending
to zero may be taken summable along the sequence. -/
theorem prob_plane (hL : IsLen α Λ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ x y, |y| < π * (row α r).c → I r x y = JD α H r x y)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {e k : ℕ → ℕ → ℂ → ℂ} (he : ∀ L, EdgeP (π*α) (e L) (k L))
    (hE : ∀ l : ℕ, ∀ᵐ p : ℝ × ℝ, (∀ L, e L l (wL p) ≠ 0) ∧
      Tendsto (fun L => lg (N L) (e L l (wL p))) atTop (𝓝 (Th p.1 (p.2 - π + 2 * l * (π*α)))))
    (hk : ∀ i : ℕ, ∀ᵐ p : ℝ × ℝ, (∀ L, k L i (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (k L i (wL p))) atTop (𝓝 0))
    {Q : ∀ L, Ω L → ℂ → ℂ} {Vr : ∀ L, Ω L → ℝ → ℝ → ℝ} {κr : ∀ L, Ω L → ℝ}
    (hQ : ∀ L ω, ∀ᵐ p : ℝ × ℝ, Q L ω (wL p) ≠ 0 ∧ lg (N L) (Q L ω (wL p)) = Vr L ω p.1 p.2 + κr L ω)
    (hQp : ∀ L ω, ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Q L ω (w + (2 * π : ℝ) * Complex.I) = ς * Q L ω w)
    (hF : LimitABp Λ α I P N fun L ω i j => fused (e L) (Q L ω) (π*α) i j)
    {mass : ∀ L, Ω L → ℝ} {ν : ℝ} (hmass : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |mass L ω - ν|}) atTop (𝓝 0))
    {ι : Type*} [Countable ι] {aux : ι → ∀ L, Ω L → ℝ≥0∞} (haux : ∀ i, Tendsto (fun L => ∫⁻ ω, aux i L ω ∂P L) atTop (𝓝 0))
    (hauxf : ∀ i L ω, aux i L ω ≠ ⊤) {B : ∀ L, Set (Ω L)}
    (hcomp : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), StrictMono φ → Tendsto (fun k => mass (φ k) (ω k)) atTop (𝓝 ν) →
      (∀ i, ∑' k, aux i (φ k) (ω k) ≠ ⊤) → ∃ (ψ : ℕ → ℕ) (V₀ : ℝ → ℝ → ℝ), StrictMono ψ ∧
        (∀ᵐ p : ℝ × ℝ, Tendsto (fun k => Vr (φ (ψ k)) (ω (ψ k)) p.1 p.2) atTop (𝓝 (V₀ p.1 p.2))) ∧
        ((∀ᵐ p : ℝ × ℝ, PtL α H Λ (fun s => V₀ p.1 (π + s)) p.1 p.2 (fun k => N (φ (ψ k))) (fun k => κr (φ (ψ k)) (ω (ψ k)))
            (fun k l => e (φ (ψ k)) l (wL (p.1, π + p.2)))
            (fun k l => Q (φ (ψ k)) (ω (ψ k)) (wL (p.1, π + p.2) + ((2*(l:ℝ) - 1) * (π*α) : ℝ) * Complex.I))) →
          ∃ k, ω (ψ k) ∉ B (φ (ψ k)))) :
    Tendsto (fun L => P L (B L)) atTop (𝓝 0) := by
  classical
  have hw : ∀ r : ℕ, 1 ≤ r ∧ (r:ℕ∞) ≤ Λ → 0 < π * (row α r).c := fun r hr => mul_pos Real.pi_pos (hL.c_pos hr.1 hr.2)
  let G : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ := fun L ω i j => fused (e L) (Q L ω) (π*α) i j
  let a : ((ℕ × ℕ) ⊕ ℕ) ⊕ ι → ∀ L, Ω L → ℝ≥0∞ := Sum.elim (Sum.elim
    (fun s L ω => if 1 ≤ s.1 ∧ (s.1:ℕ∞) ≤ Λ then volume (FailP α I (N L) (G L ω) s.1 (Kbox (π * (row α s.1).c) s.2) (1/((s.2:ℝ)+1))) else 0)
    (fun n L ω => {ω | 1/((n:ℝ)+1) ≤ |mass L ω - ν|}.indicator 1 ω)) aux
  have ha : ∀ i, Tendsto (fun L => ∫⁻ ω, a i L ω ∂P L) atTop (𝓝 0) := by
    rintro ((⟨r, n⟩ | n) | i)
    · by_cases hr : 1 ≤ r ∧ (r:ℕ∞) ≤ Λ
      · refine (hF r hr.1 hr.2 (Kbox (π * (row α r).c) n) (Kbox_compact _ _) (fun p hp => Kbox_lt (hw r hr) hp) (1/((n:ℝ)+1))
          (by positivity)).congr fun L => ?_
        simp only [a, Sum.elim_inl, ite_eq_left hr, G]
      · refine tendsto_const_nhds.congr fun L => ?_
        simp only [a, Sum.elim_inl, ite_eq_right hr, lintegral_zero]
    · refine (hmass (1/((n:ℝ)+1)) (by positivity)).congr fun L => ?_
      simp only [a, Sum.elim_inl, Sum.elim_inr]
      rw [lintegral_indicator_one (MeasurableSet.of_discrete)]
    · exact haux i
  have hf : ∀ i L ω, a i L ω ≠ ⊤ := by
    rintro ((⟨r, n⟩ | n) | i) L ω
    · simp only [a, Sum.elim_inl]
      split_ifs
      · exact ne_top_of_le_ne_top (Kbox_compact (π * (row α r).c) n).measure_lt_top.ne (measure_mono fun p hp => hp.1)
      · simp
    · simp only [a, Sum.elim_inl, Sum.elim_inr]
      by_cases hω : ω ∈ {ω | 1/((n:ℝ)+1) ≤ |mass L ω - ν|}
      · rw [indicator_of_mem hω]; simp
      · rw [indicator_of_notMem hω]; simp
    · exact hauxf i L ω
  refine prob_core' P ha hf fun φ ω hφ hsum => ?_
  have hm : Tendsto (fun k => mass (φ k) (ω k)) atTop (𝓝 ν) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hsum (.inl (.inr n)))
    have h2 := h1.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ≥0∞) < 1))
    obtain ⟨k₀, h3⟩ := eventually_atTop.1 h2
    refine ⟨k₀, fun k hk => ?_⟩
    have h4 := h3 k (by omega)
    rw [Real.dist_eq]
    refine lt_trans (not_le.1 fun h5 => ?_) hn
    simp only [a, Sum.elim_inl, Sum.elim_inr] at h4
    rw [indicator_of_mem (by exact h5)] at h4
    exact lt_irrefl _ h4
  obtain ⟨ψ, V₀, hψ, hV, hfin⟩ := hcomp φ ω hφ hm fun i => hsum (.inr i)
  -- (3.15) almost everywhere along the sequence
  have hF' : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c →
      ((∀ᶠ k in atTop, G (φ k) (ω k) 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0) ∧
        Tendsto (fun k => lg (N (φ k)) (G (φ k) (ω k) 0 ((row α r).u + (row α r).v) (wP α r p))) atTop
          (𝓝 (edgeH α 0 (wP α r p) + I r p.1 p.2))) ∧
      ((∀ᶠ k in atTop, G (φ k) (ω k) 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0) ∧
        Tendsto (fun k => lg (N (φ k)) (G (φ k) (ω k) 1 ((row α r).u + (row α r).v + 1) (wP α r p))) atTop
          (𝓝 (edgeH α ((row α r).u + (row α r).v) (wP α r p) - I r p.1 p.2))) := by
    intro r hr hr'
    have h1 : ∀ᵐ p : ℝ × ℝ, ∀ n : ℕ, ∀ᶠ k in atTop,
        p ∉ FailP α I (N (φ k)) (G (φ k) (ω k)) r (Kbox (π * (row α r).c) n) (1/((n:ℝ)+1)) := by
      refine ae_all_iff.2 fun n => ae_eventually_notMem ?_
      have h2 := hsum (.inl (.inl (r, n)))
      simp only [a, Sum.elim_inl, ite_eq_left (show 1 ≤ r ∧ (r:ℕ∞) ≤ Λ from ⟨hr, hr'⟩)] at h2
      exact h2
    filter_upwards [h1] with p hp hpt
    have h2 : ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, (G (φ k) (ω k) 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0 ∧
        |lg (N (φ k)) (G (φ k) (ω k) 0 ((row α r).u + (row α r).v) (wP α r p)) - (edgeH α 0 (wP α r p) + I r p.1 p.2)| <
          1/((n:ℝ)+1)) ∧ (G (φ k) (ω k) 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0 ∧
        |lg (N (φ k)) (G (φ k) (ω k) 1 ((row α r).u + (row α r).v + 1) (wP α r p)) -
          (edgeH α ((row α r).u + (row α r).v) (wP α r p) - I r p.1 p.2)| < 1/((n:ℝ)+1)) := by
      filter_upwards [Kbox_mem (hw r ⟨hr, hr'⟩) hpt] with n hn
      filter_upwards [hp n] with k hk
      by_contra h3
      exact hk ⟨hn, h3⟩
    obtain ⟨n₀, hn₀⟩ := h2.exists
    have h5 : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, (∀ᶠ k in atTop, (G (φ k) (ω k) 0 ((row α r).u + (row α r).v) (wP α r p) ≠ 0 ∧
        |lg (N (φ k)) (G (φ k) (ω k) 0 ((row α r).u + (row α r).v) (wP α r p)) - (edgeH α 0 (wP α r p) + I r p.1 p.2)| <
          1/((n:ℝ)+1)) ∧ (G (φ k) (ω k) 1 ((row α r).u + (row α r).v + 1) (wP α r p) ≠ 0 ∧
        |lg (N (φ k)) (G (φ k) (ω k) 1 ((row α r).u + (row α r).v + 1) (wP α r p)) -
          (edgeH α ((row α r).u + (row α r).v) (wP α r p) - I r p.1 p.2)| < 1/((n:ℝ)+1))) ∧ 1/((n:ℝ)+1) < ε := fun ε hε =>
      (h2.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))).exists
    refine ⟨⟨hn₀.mono fun k hk => hk.1.1, ?_⟩, hn₀.mono fun k hk => hk.2.1, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨n, h3, h4⟩ := h5 ε hε
      filter_upwards [h3] with k hk
      rw [Real.dist_eq]
      exact hk.1.2.trans h4
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨n, h3, h4⟩ := h5 ε hε
      filter_upwards [h3] with k hk
      rw [Real.dist_eq]
      exact hk.2.2.trans h4
  have hψ' := hψ.tendsto_atTop
  have hφψ := (hφ.comp hψ).tendsto_atTop
  refine (hfin ?_).imp' ψ fun k hk => hk
  have h9 := ptL_ae (α := α) (H := H) hI (N := fun k => N (φ (ψ k))) (κ := fun k => κr (φ (ψ k)) (ω (ψ k)))
    (hN.comp hφψ) (e := fun k => e (φ (ψ k))) (k := fun j => k (φ (ψ j))) (fun j => he _)
    (fun l => (hE l).mono fun p hp => ⟨fun j => hp.1 _, hp.2.comp hφψ⟩) (fun i => (hk i).mono fun p hp => ⟨fun j => hp.1 _, hp.2.comp hφψ⟩)
    (Q := fun k => Q (φ (ψ k)) (ω (ψ k))) (Vk := fun k => Vr (φ (ψ k)) (ω (ψ k))) (V₀ := V₀) (fun k => hQ _ _) (fun k => hQp _ _) hV
    fun r hr hr' => (hF' r hr hr').mono fun p hp hy =>
      ⟨⟨hψ'.eventually (hp hy).1.1, (hp hy).1.2.comp hψ'⟩, hψ'.eventually (hp hy).2.1, (hp hy).2.2.comp hψ'⟩
  exact h9

end Main

/-! ### The edge factors (eq:edge) -/

namespace Edge

/-- The factor k_i in h_{l+i}(w) = k_i(w) h_l(w + 2iη): 𝔱^{-i} for periodic chains and r_i for open chains. -/
def fac (s c : ℂ → ℂ) (η : ℂ) : Ends → ℕ → ℂ → ℂ
  | .per tw _ => fun i _ => (tw ^ i)⁻¹
  | .op gm gp => rEnd s c η gm gp

theorem rEnd_add (s c : ℂ → ℂ) (η : ℂ) (gm gp : ℝ) (i l : ℕ) (w : ℂ) :
    rEnd s c η gm gp (l+i) w = rEnd s c η gm gp i w * rEnd s c η gm gp l (w + 2 * i * η) := by
  unfold rEnd
  rw [add_comm l i, Finset.prod_range_add]
  refine congrArg _ (Finset.prod_congr rfl fun x _ => ?_)
  have h : w/2 + ((i + x : ℕ) : ℂ) * η = (w + 2 * i * η)/2 + x * η := by push_cast; ring
  rw [h]

theorem fac_ae (e : Ends) (η : ℂ) (i : ℕ) : ∀ᵐ p : ℝ × ℝ, fac Complex.sinh Complex.cosh η e i (wL p) ≠ 0 := by
  cases e with
  | per tw h => exact ae_of_all _ fun p => inv_ne_zero (pow_ne_zero _ h)
  | op gm gp =>
    have h1 : ∃ v, Complex.sinh v ≠ 0 := ⟨((1:ℝ) : ℂ), by
      rw [← Complex.ofReal_sinh]; exact_mod_cast (Real.sinh_pos_iff.2 one_pos).ne'⟩
    filter_upwards [cOpen_ae η gm gp Complex.differentiable_sinh Complex.differentiable_cosh Complex.sinh_zero
      (by rw [Complex.cosh_zero]; exact one_ne_zero) h1 i] with p hp h2
    refine hp ?_
    change rEnd _ _ _ _ _ _ _ = 0 at h2
    unfold cOpen
    rw [h2, zero_mul, zero_div]

theorem bEnd_pi (η : ℂ) (g : ℝ) (v : ℂ) : bEnd Complex.sinh Complex.cosh η g (v + π * Complex.I) = -bEnd Complex.sinh Complex.cosh η g v := by
  unfold bEnd
  rw [Complex.sinh_add, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_pi, Complex.cos_pi]
  ring

theorem BEnd_pi (η : ℂ) (gm gp : ℝ) (v : ℂ) :
    BEnd Complex.sinh Complex.cosh η gm gp (v + π * Complex.I) = BEnd Complex.sinh Complex.cosh η gm gp v := by
  unfold BEnd; rw [bEnd_pi, bEnd_pi]; ring

theorem BEnd_neg_pi (η : ℂ) (gm gp : ℝ) (v : ℂ) :
    BEnd Complex.sinh Complex.cosh η gm gp (-(v + π * Complex.I)) = BEnd Complex.sinh Complex.cosh η gm gp (-v) := by
  rw [← BEnd_pi η gm gp (-(v + π * Complex.I))]
  congr 1; ring

theorem sinh_pi (v : ℂ) : Complex.sinh (v + π * Complex.I) = -Complex.sinh v := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, Complex.sin_pi, Complex.cos_pi]; ring

theorem perP (t : ℝ) (L : ℕ) (tw : ℂ) :
    EdgeP t (hPer Complex.sinh (t * Complex.I) tw L) (fun i _ => (tw ^ i)⁻¹) := by
  refine ⟨fun i l w => ?_, (-1)^L, by simp, fun l w => ?_⟩
  · have h : w/2 + ((l + i : ℕ) : ℂ) * (t * Complex.I) = (w + (2 * i * t : ℝ) * Complex.I)/2 + l * (t * Complex.I) := by push_cast; ring
    unfold hPer
    rw [h, pow_add, mul_inv]; ring
  · have h : (w + (2 * π : ℝ) * Complex.I)/2 + l * (t * Complex.I) = (w/2 + l * (t * Complex.I)) + π * Complex.I := by push_cast; ring
    unfold hPer
    rw [h, sinh_pi, neg_pow]; ring

theorem opP (t : ℝ) (L : ℕ) (gm gp : ℝ) :
    EdgeP t (hOpen Complex.sinh Complex.cosh (t * Complex.I) gm gp L) (rEnd Complex.sinh Complex.cosh (t * Complex.I) gm gp) := by
  refine ⟨fun i l w => ?_, 1, by simp, fun l w => ?_⟩
  · have h : w/2 + ((l + i : ℕ) : ℂ) * (t * Complex.I) = (w + (2 * i * t : ℝ) * Complex.I)/2 + l * (t * Complex.I) := by push_cast; ring
    have h' : w + 2 * i * (t * Complex.I) = w + (2 * i * t : ℝ) * Complex.I := by push_cast; ring
    unfold hOpen
    rw [rEnd_add, h, h']; ring
  · have e3 : ∀ l : ℕ, (w + (2 * π : ℝ) * Complex.I)/2 + l * (t * Complex.I) = (w/2 + l * (t * Complex.I)) + π * Complex.I :=
      fun l => by push_cast; ring
    have h1 : rEnd Complex.sinh Complex.cosh (t * Complex.I) gm gp l (w + (2 * π : ℝ) * Complex.I) =
        rEnd Complex.sinh Complex.cosh (t * Complex.I) gm gp l w := by
      unfold rEnd
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [e3, BEnd_pi, BEnd_neg_pi]
    unfold hOpen
    rw [h1, e3, BEnd_neg_pi, sinh_pi, (show Even (2*L) from even_two_mul L).neg_pow,
      show 2 * (w/2 + l * (t * Complex.I) + π * Complex.I) = 2 * (w/2 + l * (t * Complex.I)) + π * Complex.I + π * Complex.I by ring,
      sinh_pi, sinh_pi]
    ring

/-- The edge factors (eq:edge) with 𝗌 = sinh, 𝖼 = cosh, η = it. -/
theorem edgeP (e : Ends) (t : ℝ) (L : ℕ) :
    EdgeP t (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (fac Complex.sinh Complex.cosh (t * Complex.I) e) := by
  cases e with
  | per tw h => exact perP t L tw
  | op gm gp => exact opP t L gm gp

/-- Their normalized logarithms: log|h_l|/(rL) → log|sinh(w/2 + lη)|. -/
theorem lim (e : Ends) (α : ℝ) (l : ℕ) : ∀ᵐ p : ℝ × ℝ,
    (∀ L, e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (wL p) ≠ 0) ∧
      Tendsto (fun L => lg ((e.r * L : ℕ) : ℝ) (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (wL p))) atTop
        (𝓝 (Th p.1 (p.2 - π + 2 * l * (π*α)))) := by
  have h1 : ∃ v, Complex.sinh v ≠ 0 := ⟨((1:ℝ) : ℂ), by
    rw [← Complex.ofReal_sinh]; exact_mod_cast (Real.sinh_pos_iff.2 one_pos).ne'⟩
  have h2 : ∀ᵐ p : ℝ × ℝ, Complex.sinh (wL p/2 + l * ((π*α : ℝ) * Complex.I)) ≠ 0 := by
    obtain ⟨v, hv⟩ := h1
    refine entire_ae (F := fun w => Complex.sinh (w/2 + l * ((π*α : ℝ) * Complex.I))) (Complex.differentiable_sinh.comp (by fun_prop))
      ⟨2 * (v - l * ((π*α : ℝ) * Complex.I)), ?_⟩
    rwa [show 2 * (v - l * ((π*α : ℝ) * Complex.I))/2 + l * ((π*α : ℝ) * Complex.I) = v by ring]
  filter_upwards [h2, e.c₀_ae Complex.differentiable_sinh Complex.differentiable_cosh Complex.sinh_zero
    (by rw [Complex.cosh_zero]; exact one_ne_zero) h1 l] with p hp hc
  have h3 := edge_lim e.tendsto_rL hp (c := fun _ => e.c₀ Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) l (wL p)) (fun _ => hc)
    (edge_fixed e.tendsto_rL _)
  have h4 : ∀ L, e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L l (wL p) = e.c₀ Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) l (wL p) *
      Complex.sinh (wL p/2 + l * ((π*α : ℝ) * Complex.I)) ^ (e.r * L) := fun L => e.h_eq _ _ _ _ _ _
  simp only [h4]
  refine ⟨h3.1, ?_⟩
  rw [← log_sinh_Th]
  have h5 : ((p.1 : ℂ) + ((π + (p.2 - π + 2 * l * (π*α)) : ℝ) : ℂ) * Complex.I)/2 = wL p/2 + l * ((π*α : ℝ) * Complex.I) := by
    unfold wL; push_cast; ring
  rw [h5]
  exact h3.2

end Edge

#print axioms wP_eq
#print axioms edgeH_zero
#print axioms edgeH_D
#print axioms ptL_ae
#print axioms prob_plane
#print axioms Edge.edgeP
#print axioms Edge.lim
#print axioms Edge.fac_ae
end XXZ.AnnalsGibbs.TBA.Ang
end
