import Modulus
import Dual

/-! An eigenfunction at the maximal modulus cannot vanish at either empty site.
The only path geometry input is Access for the real operator. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

variable {b Δ z θ : ℝ} {f : H} {μ : ℂ} {r : ℝ} {φ : StrongDual ℝ RSpace}

theorem supports_eigen_modulus (h : tilt b Δ z θ f = μ • f) (hμ : μ ≠ 0) :
    Supported (modulus f) := by
  have h1 := weighted_ae b Δ z θ f
  rw [h] at h1
  unfold Supported
  filter_upwards [h1,modulus_ae f,Lp.coeFn_smul μ f] with s hs hm he
  intro hs'
  rw [he, Pi.smul_apply,smul_eq_mul] at hs
  have hz : μ * f s = 0 := hs.trans (by simp [weighted,link,hs'])
  rw [hm, (mul_eq_zero.mp hz).resolve_left hμ, norm_zero]

theorem supports_real_eigen {g : RSpace} (hr : 0 < r) (he : realStep b Δ z g = r • g) :
    Supported g := by
  have h := supported_step b Δ z g
  rw [he] at h
  unfold Supported at *
  filter_upwards [h,Lp.coeFn_smul r g] with s hs hs'
  intro hi
  exact (mul_eq_zero.mp (hs'.symm.trans (hs hi))).resolve_left hr.ne'

theorem eigen_atoms {g : RSpace} (ha : Access (realStep b Δ z)) (hr : 0 < r)
    (hg : 0 ≤ g) (hg0 : g ≠ 0) (he : realStep b Δ z g = r • g) (n : Bool) :
    0 < g (base n) := by
  obtain ⟨m,hm⟩ := ha.1 g hg hg0 (supports_real_eigen hr he)
  have hp : ∀ k : ℕ, (realStep b Δ z ^ k) g = r ^ k • g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he,smul_smul,pow_succ]
  rw [hp] at hm
  have hb : 0 < g (base false) := by
    have hq := at_atom (mass_base false) (Lp.coeFn_smul (r^m) g)
    rw [hq, Pi.smul_apply, smul_eq_mul] at hm
    exact pos_of_mul_pos_right hm (pow_pos hr m).le
  have hle := step_pos b Δ z _ (sub_nonneg.mpr (atom_lower_bound g hg false))
  rw [map_sub, map_smul,he,sub_nonneg] at hle
  have hj := at_atom (mass_base n) ((Lp.coeFn_le _ _).mpr hle)
  rw [at_atom (mass_base n) (Lp.coeFn_smul _ _),
    at_atom (mass_base n) (Lp.coeFn_smul r _),Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, atom_step] at hj
  exact pos_of_mul_pos_right ((mul_pos hb (empty_to_empty _ _ _ _ _)).trans_le hj) hr.le

theorem saturated {g : RSpace} (ha : Access (realStep b Δ z)) (hr : 0 < r)
    (hn : φ ≠ 0) (hp : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (he : φ.comp (realStep b Δ z) = r • φ)
    (hg : 0 ≤ g) (hg0 : g ≠ 0) (hs : Supported g)
    (hl : r ≤ ‖μ‖) (hd : ‖μ‖ • g ≤ realStep b Δ z g) :
    ‖μ‖ = r ∧ realStep b Δ z g = ‖μ‖ • g := by
  have hy := dual_pos ha hr hn hp he hg hg0 hs
  have ha' : φ (realStep b Δ z g) = r * φ g := DFunLike.congr_fun he g
  have hc := hp _ (sub_nonneg.mpr hd)
  rw [map_sub,ha',map_smul,smul_eq_mul,sub_nonneg] at hc
  have heq : ‖μ‖ = r := le_antisymm (le_of_mul_le_mul_right hc hy) hl
  refine ⟨heq, sub_eq_zero.mp ?_⟩
  by_contra hne
  have ht : Supported (realStep b Δ z g - ‖μ‖ • g) := by
    unfold Supported at *
    filter_upwards [supported_step b Δ z g,hs,Lp.coeFn_smul ‖μ‖ g,
      Lp.coeFn_sub (realStep b Δ z g) (‖μ‖ • g)] with s hj hk hq he'
    intro hi
    rw [he',Pi.sub_apply,hj hi,hq,Pi.smul_apply,hk hi,smul_zero,sub_zero]
  have hx := dual_pos ha hr hn hp he (sub_nonneg.mpr hd) hne ht
  rw [map_sub,map_smul,smul_eq_mul,ha',heq,sub_self] at hx
  exact (lt_irrefl _ hx)

theorem peripheral (ha : Access (realStep b Δ z)) (hr : 0 < r)
    (hn : φ ≠ 0) (hp : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (he : φ.comp (realStep b Δ z) = r • φ)
    (hf : f ≠ 0) (hv : tilt b Δ z θ f = μ • f)
    (hμ : r ≤ ‖μ‖) (ht : |θ| ≤ Real.pi) :
    μ = (r : ℂ) ∧ θ = 0 ∧ f (base false) ≠ 0 := by
  have hnμ := hr.trans_le hμ
  have hs := supports_eigen_modulus hv (norm_pos_iff.mp hnμ)
  have hd := domination b Δ z θ f
  rw [hv,modulus_smul] at hd
  obtain ⟨h1,h2⟩ := saturated ha hr hn hp he (modulus_pos f) (modulus_ne hf) hs hμ hd
  have hf' (n : Bool) : f (base n) ≠ 0 := by
    have ha' := eigen_atoms ha hnμ (modulus_pos f) (modulus_ne hf) h2 n
    rw [at_atom (mass_base n) (modulus_ae f)] at ha'
    exact norm_pos_iff.mp ha'
  have he' : modulus (tilt b Δ z θ f) = realStep b Δ z (modulus f) := by
    rw [hv,modulus_smul,h2]
  have h0 := loop_phase hv he' false (hf' false)
  have h3 := loop_phase hv he' true (hf' true)
  simp only [Bool.false_eq_true,↓reduceIte, one_mul,h1] at h0 h3
  have hh := loops (θ := θ) (a := 1) (u := (r:ℂ)) (v := (r:ℂ))
    (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.ofReal_ne_zero.mpr hr.ne')
    (one_mul _).symm (by rw [one_mul]; exact h3.trans h0.symm) ht
  exact ⟨h0.symm,hh.2,hf' false⟩

end XXZ.AnnalsGibbs.Original
