import StringsIX.GridIXLevels
import StringsIX.TieCompare
import Mathlib.Analysis.Complex.RealDeriv

/-! The derivative on the phase's real slice is the normal derivative of
its imaginary part. The logarithmic modulus identity supplies the signs
and the factor 2π entering both the grid density and the tie comparison. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


open Real InnerProductSpace
variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}

theorem normal_im (hp : DifferentiableAt ℂ P z) :
    HasDerivAt (fun t : ℝ => (P (Tie.step z t)).im) (deriv P z).re 0 := by
  have ha : HasDerivAt (fun t : ℂ => z + t * I) I ((0:ℝ):ℂ) := by
    simpa using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const I).const_add z)
  have hd : HasDerivAt P (deriv P z) (z + ((0:ℝ):ℂ) * I) := by
    simpa using hp.hasDerivAt
  have hg := ((hd.comp ((0:ℝ):ℂ) ha).mul_const (-I)).real_of_complex
  simpa [Function.comp_def,Tie.step] using hg

def normal (P : ℂ → ℂ) (σ n : ℝ) (z : ℂ) :=
  deriv (fun t : ℝ => Real.log ‖wave σ n (P (Tie.step z t))‖) 0 / (π*n)

theorem normal_eq (hp : DifferentiableAt ℂ P z) (hn : 0 < n) :
    normal P σ n z = -2 * σ * (deriv P z).re := by
  unfold normal
  simp_rw [log_wave]
  rw [((normal_im hp).const_mul _).deriv,div_eq_iff (mul_pos pi_pos hn).ne']
  ring

variable {F : ℕ → ℂ → ℂ} {L : ℕ → ℝ} {T d : ℝ}

theorem derivative_tendsto (hp : ∀ᶠ i in atTop, DifferentiableAt ℂ (F i) z)
    (hn : ∀ᶠ i in atTop, 0 < L i) (hσ : σ = 1 ∨ σ = -1)
    (ht : Tendsto (fun i => normal (F i) σ (L i) z) atTop (𝓝 (-2*σ*T))) :
    Tendsto (fun i => (deriv (F i) z).re) atTop (𝓝 T) := by
  have hs : -2 * σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  have hh := ht.div_const (-2*σ)
  rw [mul_div_cancel_left₀ _ hs] at hh
  apply hh.congr'
  filter_upwards [hp,hn] with i hi h
  rw [normal_eq hi h,mul_div_cancel_left₀ _ hs]

theorem abs_normal_limit (hp : ∀ᶠ i in atTop, DifferentiableAt ℂ (F i) z)
    (hn : ∀ᶠ i in atTop, 0 < L i) (hσ : σ = 1 ∨ σ = -1)
    (ht : Tendsto (fun i => (deriv (F i) z).re) atTop (𝓝 T)) (hT : 0 ≤ T)
    (hd : Tendsto (fun i => π * normal (F i) σ (L i) z) atTop (𝓝 d)) :
    |d| = 2*π*T := by
  have hs : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
  have hh : d = π * (-2 * σ * T) := by
    apply tendsto_nhds_unique hd
    apply ((ht.const_mul (-2*σ)).const_mul π).congr'
    filter_upwards [hp,hn] with i hi h
    rw [normal_eq hi h]
  rw [hh,abs_mul,abs_mul,abs_mul,hs,abs_of_nonneg hT,abs_of_pos pi_pos,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- Coincident end edges contribute zero. Otherwise the same phase
supplies the two limits in the last two hypotheses. -/
def NormalData (z : ℂ) (d T : ℝ) : Prop :=
  (d = 0 ∧ T = 0) ∨ ∃ (σ : ℝ) (F : ℕ → ℂ → ℂ) (L : ℕ → ℝ),
    (σ = 1 ∨ σ = -1) ∧ (∀ᶠ i in atTop, DifferentiableAt ℂ (F i) z) ∧
    (∀ᶠ i in atTop, 0 < L i) ∧ 0 ≤ T ∧
    Tendsto (fun i => (deriv (F i) z).re) atTop (𝓝 T) ∧
    Tendsto (fun i => π * normal (F i) σ (L i) z) atTop (𝓝 d)

theorem NormalData.abs (h : NormalData z d T) : |d| = 2*π*T := by
  rcases h with ⟨rfl,rfl⟩|⟨σ,F,L,hσ,hp,hn,hT,ht,hd⟩
  · simp
  exact abs_normal_limit hp hn hσ ht hT hd

theorem gap_pos {g h t u : ℂ → ℝ} {e t₁ t₂ g₁ g₂ T₁ T₂ : ℝ}
    (hg : g z = h z) (ht : t z = u z)
    (ho : Tie.Jump (fun w => g w + h w) z (-4*π*(g₁+g₂)))
    (hi : Tie.Jump (fun w => t w + u w) z (-4*π*(t₁+t₂)))
    (hd : HasDerivAt (fun y => g (Tie.step z y) - h (Tie.step z y)) d 0)
    (he : HasDerivAt (fun y => t (Tie.step z y) - u (Tie.step z y)) e 0)
    (hZ : NormalData z d T₂) (hU : NormalData z e T₁)
    (hc : t₂ = g₁) (hw : t₁-t₂ ≤ T₁) (hv : g₁-g₂ ≤ T₂)
    (hR : 0 < R)
    (ha : HarmonicContOnCl (Tie.gap g h t u) (ball (Tie.step z R) R))
    (hb : ∀ x ∈ sphere (Tie.step z R) R, 0 ≤ Tie.gap g h t u x)
    (hp : 0 < Tie.gap g h t u (Tie.step z R))
    (hm : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 ≤ Tie.gap g h t u (Tie.step z (-y))) :
    0 < Tie.gap g h t u z :=
  sub_pos.mpr (Tie.strict hg ht ho hi hd he hZ.abs hU.abs hc hw hv hR ha hb hp hm)

theorem uniform_margin {A : Type} [Finite A] (g : A → ℂ → ℝ) (K : A → Set ℂ)
    (hk : ∀ i, IsCompact (K i)) (hc : ∀ i, ContinuousOn (g i) (K i))
    (hp : ∀ i, ∀ x ∈ K i, 0 < g i x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ x ∈ K i, ε ≤ g i x := by
  choose δ hd using fun i => (hk i).exists_forall_le' (hc i) (hp i)
  have h : IsCompact (range δ) := (finite_range _).isCompact
  obtain ⟨ε,hε,he⟩ := h.exists_forall_le' continuousOn_id
    (a:=0) (by rintro _ ⟨i,rfl⟩; exact (hd i).1)
  exact ⟨ε,hε,fun i x hx => (he _ (mem_range_self i)).trans ((hd i).2 x hx)⟩

#print axioms XXZ.StringsIX.GridIX.normal_im
#print axioms XXZ.StringsIX.GridIX.normal_eq
#print axioms XXZ.StringsIX.GridIX.derivative_tendsto
#print axioms XXZ.StringsIX.GridIX.abs_normal_limit
#print axioms XXZ.StringsIX.GridIX.NormalData.abs
#print axioms XXZ.StringsIX.GridIX.gap_pos
#print axioms XXZ.StringsIX.GridIX.uniform_margin
end XXZ.StringsIX.GridIX
end
