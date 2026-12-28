import Bridge.Hamilton
import Bridge.LinesAxis
import AnnalsGibbs.ClaudeTBAMainHg

/-!
(7.1) for the lines of the finite chain (14_limits.tex:78-93), all real Δ.

For the orthonormal joint eigenvectors ψ_i of 𝐇 of (1.1), N and the transfer matrices (`Main.JointBasis`) and their Baxter roots
in the transformed convention of 01_statement.tex:30-39 (`Lines.Roots`, `LinesAxis.RootsZ`), the eigenvalue E_i of 𝐇 with a
regular solution, Q(±it) ≠ 0, is

  ±E_i = E_vac + r⁻¹ Σ_w 𝓔(w),

with the sign - if the roots are those of the chain with -Δ (neg = true), E_vac = 0 for periodic chains and g_- + g_+ for open
chains, r = 1 or 2, and 𝓔 the function 2sin²t/(cosh w - cos t), 2sinh²t/(cosh t - cos w), 4/(1+w²) of (7.1), with the value zero
at the ends of the cylinder and at infinity.  The relation between 𝐇 and the transfer matrices is that of `Bridge.Hamilton`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Matrix
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Ham
open Main Lines LinesAxis TBA.Lim Raw
open Q.Generic.ABA.Limit (s c)
open Complex (I)

/-- The vacuum term E_vac: 0 for periodic chains and g_- + g_+ for open chains. -/
def vac : Boundary → ℝ
  | .twisted _ => 0
  | .fields gm gp => gm + gp

/-! ### One line -/

section One
variable {n k : ℕ} {z : ℂ} {t Δ : ℝ} {d : Boundary} {v : Spins (n+2) → ℂ} {f : ℂ → ℂ} {E : ℂ}

/-- An eigenvector of the transfer matrices (eq:tau) and of 𝐇 with J = 1, h = 0. -/
theorem joint_line (hv : v ≠ 0) (h : ∀ u, tauZ z (I*t) (n+2) u d *ᵥ v = f u • v) (hE : boldH 1 0 Δ d n *ᵥ v = E • v) :
    Joint z t Δ (ends d.per d.fst d.snd) d.fst true v f E := by
  rw [boldH_sel one_ne_zero, unit_one] at hE
  cases d with
  | twisted φ => exact ⟨hv, h, hE⟩
  | fields gm gp => exact ⟨hv, h, hE⟩

/-- (eq:TQ) for a multiple of the polynomial, divided by 𝗌(2u+η) for open chains, near u = 0. -/
theorem tq_near {L : ℕ} {η C : ℂ} {q : Fin (k+1) → ℂ} {Q₀ : ℂ → ℂ} (hs : Continuous (s z)) (hη : s z η ≠ 0)
    (h : (tqZ z η L k f d).RealSolution q) (hC : C ≠ 0) (hQ : ∀ x, (tqZ z η L k f d).eval q x = C * Q₀ x) :
    ∀ᶠ u in 𝓝[≠] (0:ℂ), f u * Q₀ (2*u + η) = (ends d.per d.fst d.snd).a (s z) (c z) η L u * Q₀ (2*u - η) +
      (ends d.per d.fst d.snd).d (s z) (c z) η L u * Q₀ (2*u + 3*η) := by
  have h1 : ∀ᶠ u in 𝓝 (0:ℂ), s z (2*u + η) ≠ 0 := by
    have h2 : ContinuousAt (fun u : ℂ => s z (2*u + η)) 0 := by fun_prop
    exact h2.eventually_ne (by simpa using hη)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with u hu
  have h2 := h.2.1 u
  cases d with
  | twisted φ =>
    have h3 : f u * (tqZ z η L k f (.twisted φ)).eval q (2*u + η) =
        s z (u + η) ^ L * (tqZ z η L k f (.twisted φ)).eval q (2*u - η) +
          Q.twist φ * s z u ^ L * (tqZ z η L k f (.twisted φ)).eval q (2*u + 3*η) := h2
    rw [hQ, hQ, hQ] at h3
    apply mul_left_cancel₀ hC
    change C * (f u * Q₀ (2*u + η)) = C * (s z (u + η) ^ L * Q₀ (2*u - η) + Q.twist φ * s z u ^ L * Q₀ (2*u + 3*η))
    linear_combination h3
  | fields gm gp =>
    have h3 : s z (2*u + η) * f u * (tqZ z η L k f (.fields gm gp)).eval q (2*u + η) =
        s z (2*u + 2*η) * Lim.BEnd (s z) (c z) η gm gp u * s z (u + η) ^ (2*L) *
            (tqZ z η L k f (.fields gm gp)).eval q (2*u - η) +
          s z (2*u) * Lim.BEnd (s z) (c z) η gm gp (-u - η) * s z u ^ (2*L) *
            (tqZ z η L k f (.fields gm gp)).eval q (2*u + 3*η) := h2
    rw [hQ, hQ, hQ] at h3
    change f u * Q₀ (2*u + η) =
      s z (2*u + 2*η) * Lim.BEnd (s z) (c z) η gm gp u * s z (u + η) ^ (2*L) / s z (2*u + η) * Q₀ (2*u - η) +
        s z (2*u) * Lim.BEnd (s z) (c z) η gm gp (-u - η) * s z u ^ (2*L) / s z (2*u + η) * Q₀ (2*u + 3*η)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hu]
    apply mul_left_cancel₀ hC
    linear_combination h3

theorem vac_eq (d : Boundary) : (ends d.per d.fst d.snd).vac = vac d := by cases d <;> rfl
theorem ends_r (d : Boundary) : (ends d.per d.fst d.snd).r = d.r := by cases d <;> rfl

theorem s_one : s 1 = Complex.sinh := by
  funext u; rw [Q.Generic.ABA.Limit.s_ne one_ne_zero, one_mul, inv_one, one_mul]

theorem c_one : c 1 = Complex.cosh := by
  funext u; rw [Q.Generic.ABA.Limit.c, one_mul]

/-- **(7.1) for one line at Δ = 1**, 𝓔(w) = 4/(1+w²), with the value zero at infinity. -/
theorem energy_line_isotropic (hv : v ≠ 0) (hE : boldH 1 0 1 d n *ᵥ v = E • v) {m : ℕ} {r : Fin m → ℂ ⊕ Unit}
    (h : IsLineZ 0 rational (n+2) k d v r) (hp : rational.Q r I ≠ 0) (hm : rational.Q r (-I) ≠ 0) :
    E = vac d + (∑ i, Sum.elim (fun w => bare phiR 1 1 w) (fun _ => 0) (r i)) / d.r := by
  obtain ⟨f, q, C, h1, h2, hC, h3⟩ := h
  have hη : I * ((1:ℝ):ℂ) = I := by rw [Complex.ofReal_one, mul_one]
  have hs : s 0 = id := Q.Generic.ABA.Limit.s_zero
  have hc : c 0 = fun _ => 1 := Q.Generic.ABA.Limit.c_zero
  have h4 := tq_near (by rw [hs]; exact continuous_id) (by rw [hs]; exact (show I * ((1:ℝ):ℂ) ≠ 0 by simp)) h2 hC h3
  have h5 := hamilton_isotropic (Nat.le_add_left 2 n) (joint_line hv h1 hE)
  rw [show rational.t = 1 from rfl, hη, hs, hc] at h4
  have h6 := energy_H_isotropic (ends d.per d.fst d.snd) (Nat.le_add_left 2 n) (fun i => Regime.toSph (r i))
    (by rw [Main.Qline_eq]; exact hp) (by rw [Main.Qline_eq]; exact hm) (by rw [Main.Qline_eq]; exact h4) h5
  rw [h6, vac_eq, ends_r]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  cases r i <;> rfl

/-- **(7.1) for one line at Δ > 1**, t = arcosh Δ, 𝓔(w) = 2 sinh²t/(cosh t - cos w), with the value zero at the ends. -/
theorem energy_line_easyAxis (hΔ : 1 < Δ) (hv : v ≠ 0) (hE : boldH 1 0 Δ d n *ᵥ v = E • v) {m : ℕ} {r : Fin m → ℂ ⊕ Bool}
    (h : IsLineZ I (trigonometric Δ) (n+2) k d v r) (hp : (trigonometric Δ).Q r (Real.arcosh Δ * I) ≠ 0)
    (hm : (trigonometric Δ).Q r (-(Real.arcosh Δ * I)) ≠ 0) :
    E = vac d + (∑ i, Sum.elim (fun w => bare phiT (Real.sinh (Real.arcosh Δ)) (Real.arcosh Δ) w) (fun _ => 0) (r i)) / d.r := by
  obtain ⟨f, q, C, h1, h2, hC, h3⟩ := h
  have hs : s I = Complex.sin := Q.Generic.ABA.Limit.s_I
  have hc : c I = Complex.cos := Q.Generic.ABA.Limit.c_I
  have h4 := tq_near (by rw [hs]; exact Complex.continuous_sin) (model_trigonometric hΔ).ne h2 hC h3
  rw [show (trigonometric Δ).t = Real.arcosh Δ from rfl, hs, hc, mul_comm I] at h4
  have h5 := joint_line hv h1 hE
  have h6 := hamilton_easyAxis (Nat.le_add_left 2 n) (Real.arcosh_pos hΔ) (e := ends d.per d.fst d.snd) (φ := d.fst)
    (down := true) (w := v) (τ := f) (E := E) (by rw [Real.cosh_arcosh hΔ.le]; exact h5)
  rw [Real.cosh_arcosh hΔ.le] at h6
  have h7 := energy_H_easyAxis (ends d.per d.fst d.snd) hΔ (Nat.le_add_left 2 n) r rfl
    (by rw [Main.Qcirc_eq (Δ := Δ)]; exact hp) (by rw [Main.Qcirc_eq (Δ := Δ)]; exact hm)
    (by rw [Main.Qcirc_eq (Δ := Δ)]; exact h4) h6
  rw [h7, vac_eq, ends_r]

/-- **(7.1) for one line at Δ = cos πα, 0 < α < 1**, t = πα, 𝓔(w) = 2 sin²t/(cosh w - cos t), with the value zero at the ends,
including open chains at Δ = 0. -/
theorem energy_line_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (hv : v ≠ 0)
    (hE : boldH 1 0 (Real.cos (π * α)) d n *ᵥ v = E • v) {m : ℕ} {r : Fin m → ℂ ⊕ Bool}
    (h : IsLine (n+2) k (π * α) d v r) (hp : (hyperbolic α).Q r ((π * α : ℝ) * I) ≠ 0)
    (hm : (hyperbolic α).Q r (-((π * α : ℝ) * I)) ≠ 0) :
    E = vac d + (∑ i, Sum.elim (fun w => bare phiH (Real.sin (π * α)) (π * α) w) (fun _ => 0) (r i)) / d.r := by
  obtain ⟨f, q, C, k1, k2, hC, k3⟩ := h
  have hα : π * α / π = α := by field_simp
  rw [hα] at k3
  have e1 : tq (n+2) k (π * α) f d = tqZ 1 (I * (π * α : ℝ)) (n+2) k f d := by
    cases d <;> simp only [tq, tqZ, s_one, c_one]
  rw [e1] at k2
  have k3' : ∀ x, (tqZ 1 (I * (π * α : ℝ)) (n+2) k f d).eval q x = C * (hyperbolic α).Q r x := fun x => by rw [← e1]; exact k3 x
  have hs : s 1 (I * (π * α : ℝ)) ≠ 0 := by
    rw [s_one, mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne')
      Complex.I_ne_zero
  have h4 := tq_near (by rw [s_one]; exact Complex.continuous_sinh) hs k2 hC k3'
  rw [s_one, c_one, mul_comm I] at h4
  have h5 := joint_line hv (z := 1) (t := π * α) (f := f) (fun u => by rw [← tau_eq]; exact k1 u) hE
  have h6 := hamilton_easyPlane (Nat.le_add_left 2 n) h0 h1 h5
  have h7 := energy_H_easyPlane (ends d.per d.fst d.snd) h0 h1 (Nat.le_add_left 2 n) r rfl
    (by rw [Regime.Qplane_eq (α := α)]; exact hp) (by rw [Regime.Qplane_eq (α := α)]; exact hm)
    (by rw [Regime.Qplane_eq (α := α)]; exact h4) h6
  rw [h7, vac_eq, ends_r]
end One

/-! ### The lines of a joint eigenbasis -/

section Basis
variable {J h' : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}

/-- The boundary parameters of the line i in the transformed convention. -/
def conv' (J : ℝ) (neg : Bool) (e : Boundary) (M n : ℕ) : Boundary := (e.conv J neg fun _ => M).at (n+2)

/-- **(7.1), |Δ| = 1.** -/
theorem energy_isotropic (hJ : J ≠ 0) (B : JointBasis J h' (turn neg 1) e n) {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Unit}
    (hr : RootsZ 0 rational B r) (i : Spins (n+2)) (hp : rational.Q (r i) I ≠ 0) (hm : rational.Q (r i) (-I) ≠ 0) :
    ((turn neg (B.E i) : ℝ) : ℂ) = vac (conv' J neg e (B.M i) n) +
      (∑ j, Sum.elim (fun w => bare phiR 1 1 w) (fun _ => 0) (r i j)) / e.r := by
  have h1 := energy_line_isotropic (turned_ne (basis_ne B i)) (boldH_turned (M := fun _ => B.M i) hJ (B.energy i)) (hr i) hp hm
  rw [conv_at_r] at h1
  exact h1

/-- **(7.1), |Δ| > 1.** -/
theorem energy_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (hJ : J ≠ 0) (B : JointBasis J h' (turn neg Δ) e n)
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool} (hr : RootsZ I (trigonometric Δ) B r) (i : Spins (n+2))
    (hp : (trigonometric Δ).Q (r i) (Real.arcosh Δ * I) ≠ 0) (hm : (trigonometric Δ).Q (r i) (-(Real.arcosh Δ * I)) ≠ 0) :
    ((turn neg (B.E i) : ℝ) : ℂ) = vac (conv' J neg e (B.M i) n) +
      (∑ j, Sum.elim (fun w => bare phiT (Real.sinh (Real.arcosh Δ)) (Real.arcosh Δ) w) (fun _ => 0) (r i j)) / e.r := by
  have h1 := energy_line_easyAxis hΔ (turned_ne (basis_ne B i)) (boldH_turned (M := fun _ => B.M i) hJ (B.energy i)) (hr i) hp hm
  rw [conv_at_r] at h1
  exact h1

/-- **(7.1), |Δ| < 1**, Δ = cos πα for neg = false and -cos πα for neg = true, 0 < α < 1. -/
theorem energy_easyPlane {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (hJ : J ≠ 0) (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool} (hr : Roots B r) (i : Spins (n+2))
    (hp : (hyperbolic α).Q (r i) ((π * α : ℝ) * I) ≠ 0) (hm : (hyperbolic α).Q (r i) (-((π * α : ℝ) * I)) ≠ 0) :
    ((turn neg (B.E i) : ℝ) : ℂ) = vac (conv' J neg e (B.M i) n) +
      (∑ j, Sum.elim (fun w => bare phiH (Real.sin (π * α)) (π * α) w) (fun _ => 0) (r i j)) / e.r := by
  have h2 := energy_line_easyPlane h0 h1 (turned_ne (basis_ne B i)) (boldH_turned (M := fun _ => B.M i) hJ (B.energy i)) (hr i)
    hp hm
  rw [conv_at_r] at h2
  exact h2
end Basis

#print axioms energy_line_isotropic
#print axioms energy_line_easyAxis
#print axioms energy_line_easyPlane
#print axioms energy_isotropic
#print axioms energy_easyAxis
#print axioms energy_easyPlane
end XXZ.AnnalsGibbs.TBA.Bridge.Ham
end
