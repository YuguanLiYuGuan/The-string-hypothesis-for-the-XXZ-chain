import XXZ.PhaseFourSiteStripForm

/-! Write the angular assumptions (3) and (4) in terms of the
sines actually occurring in the local blocks. The spin M corresponds
to d=M+1, and a denotes the angle in radians. -/
noncomputable section
open Complex
open scoped Real ComplexConjugate
namespace XXZ.Step61.Site.Fusion.Spin.MetricForm
namespace Line
variable {M : ℕ} {b : Bool} {a x t : ℝ}

def phase (b : Bool) : ℝ := if b then π else 0
def parity (b : Bool) : ℝ := if b then -1 else 1
def anisotropy (a : ℝ) := (a:ℂ)*I

def point (M : ℕ) (b : Bool) (a x t : ℝ) : ℂ :=
  ((x:ℂ) + ((phase b + t:ℝ):ℂ)*I - (M+1:ℂ)*anisotropy a)/2

structure Valid (M : ℕ) (b : Bool) (a t : ℝ) : Prop where
  regular : ∀ k : ℕ, 0<k → k≤M+1 → Real.sin (k*a) ≠ 0
  positive : ∀ j : ℕ, j<M →
    0 < parity b * Real.sin ((j+1:ℝ)*a) * Real.sin ((M-j:ℕ)*a)
  shifted : ∀ k : ℕ, 0<k → k≤M → ∀ y : ℝ, |y|≤|t| → Real.sin (y+k*a) ≠ 0

def density (M : ℕ) (b : Bool) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => density M b a j *
    ((parity b * Real.sin ((j+1:ℝ)*a) * Real.sin ((M-j:ℕ)*a))/Real.sin ((j+1:ℝ)*a)^2)

theorem point_re (M : ℕ) (b : Bool) (a x t : ℝ) : (point M b a x t).re = x/2 := by
  simp [point,anisotropy]

theorem delta (M : ℕ) (b : Bool) (a x t : ℝ) :
    point M b a x t - point M b a x (-t) = anisotropy t := by
  unfold point anisotropy
  push_cast
  ring

theorem mirror (M : ℕ) (b : Bool) (a x t : ℝ) :
    Mirror M (anisotropy a) (parity b) (point M b a x t) (point M b a x (-t)) := by
  intro k hk
  have he :
      conj (point M b a x t + ((M+1-k:ℕ):ℂ)*anisotropy a) =
      point M b a x (-t) + k*anisotropy a - phase b*I := by
    unfold point anisotropy
    rw [Nat.cast_sub hk]
    push_cast
    simp only [map_add,map_sub,map_mul,map_div₀,map_natCast,map_one,map_ofNat,conj_I,conj_ofReal]
    ring
  rw [S,S,←sinh_conj,he]
  cases b <;> simp [phase,parity,sinh_sub_pi_mul_I]

theorem p_value (a : ℝ) (k : ℕ) :
    p (anisotropy a) k = (Real.sin (k*a):ℂ)*I := by
  rw [p,anisotropy,←mul_assoc,sinh_mul_I,ofReal_sin,ofReal_mul,ofReal_natCast]

theorem density_pos (h : Valid M b a t) (k : ℕ) (hk : k ≤ M) : 0 < density M b a k := by
  induction k with
  | zero => exact one_pos
  | succ j ih =>
    have he : Real.sin ((j+1:ℝ)*a) ≠ 0 := by
      simpa using h.regular (j+1) (by omega) (by omega)
    rw [density]
    exact mul_pos (ih (by omega)) (div_pos (h.positive j (by omega)) (sq_pos_of_ne_zero he))

theorem balance (h : Valid M b a t) :
    Balance M (anisotropy a) (parity b) (density M b a) where
  positive := density_pos h
  ratio k hk := by
    have he : Real.sin ((k+1:ℝ)*a) ≠ 0 := by
      simpa using h.regular (k+1) (by omega) (by omega)
    have hh : density M b a (k+1) * Real.sin ((k+1:ℝ)*a) =
        parity b * density M b a k * Real.sin ((M-k:ℕ)*a) := by
      rw [density]
      field_simp
    rw [p_value,p_value,←mul_assoc,←mul_assoc,Nat.cast_add,Nat.cast_one]
    exact congrArg (· * I) (by exact_mod_cast hh)
  sign := by cases b <;> simp [parity]
  real := by simp
  pure := by simp [anisotropy]

theorem Valid.shorter (h : Valid M b a t) {y : ℝ} (hy : |y| ≤ |t|) : Valid M b a y :=
  ⟨h.regular,h.positive,fun k hk hM z hz => h.shifted k hk hM z (hz.trans hy)⟩

theorem Valid.plus (h : Valid M b a t) (x : ℝ) (j : Fin M) :
    sinh (point M b a x t - point M b a x (-t) + M * anisotropy a -
      j.val * anisotropy a) ≠ 0 := by
  have he := h.shifted (M-j.val) (by omega) (by omega) t le_rfl
  rw [delta,show anisotropy t + M * anisotropy a - j.val * anisotropy a =
    (((t+(M-j.val:ℕ)*a:ℝ):ℂ))*I by
      rw [Nat.cast_sub j.isLt.le]; unfold anisotropy;push_cast;ring,
    sinh_mul_I,←ofReal_sin]
  exact mul_ne_zero (ofReal_ne_zero.mpr he) I_ne_zero

theorem Valid.minus (h : Valid M b a t) (x : ℝ) (j : Fin M) :
    sinh (point M b a x t - point M b a x (-t) - (j.val+1:ℂ) * anisotropy a) ≠ 0 := by
  have he := h.shifted (j.val+1) (by omega) (by omega) (-t) (abs_neg _).le
  rw [delta,show anisotropy t - (j.val+1:ℂ) * anisotropy a =
    -((((-t+(j.val+1:ℕ)*a:ℝ):ℂ))*I) by unfold anisotropy;push_cast;ring,
    sinh_neg,sinh_mul_I,←ofReal_sin]
  exact neg_ne_zero.mpr (mul_ne_zero (ofReal_ne_zero.mpr he) I_ne_zero)

end Line
end XXZ.Step61.Site.Fusion.Spin.MetricForm
end

/-! Positive definiteness for each interior point and a common
contraction on its neighborhood. Only the two finite lists of trigonometric
inequalities in (3) and (4) and the regularity of the order enter. -/
noncomputable section
open Complex Filter
open scoped Real Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion.Spin.MetricForm.Line
variable {M : ℕ} {b : Bool} {a x t : ℝ} {T : Type} [TopologicalSpace T]
  {α u v : T → ℝ}

def value (M : ℕ) (b : Bool) (a x t : ℝ) := form (density M b a)
  (Exchange.matrix M M (anisotropy a) (point M b a x t - point M b a x (-t)))

theorem strip (ha : Continuous α) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ z, Valid M b (α z) (v z)) (hx : ∀ z, u z ≠ 0) :
    Strip M (fun z => anisotropy (α z)) (fun z => point M b (α z) (u z) (v z))
      (fun z => point M b (α z) (u z) (-(v z))) (parity b) (fun z => density M b (α z)) where
  angle := by unfold anisotropy;fun_prop
  first := by unfold point anisotropy;fun_prop
  second := by unfold point anisotropy;fun_prop
  weights k hk := by
    induction k with
    | zero => exact continuous_const
    | succ j ih =>
      have hh := ih (by omega)
      simp only [density]
      apply hh.mul
      apply Continuous.div
      · exact (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul ha))).mul
          (Real.continuous_sin.comp (continuous_const.mul ha))
      · exact (Real.continuous_sin.comp (continuous_const.mul ha)).pow 2
      intro z
      exact pow_ne_zero 2 (show Real.sin ((j+1:ℝ)*α z) ≠ 0 by simpa using (h z).regular (j+1) (by omega) (by omega))
  regular z k hk hM := by
    rw [p_value]
    exact mul_ne_zero (ofReal_ne_zero.mpr ((h z).regular k hk hM)) I_ne_zero
  pure := by intro; simp [anisotropy]
  first_ne z := by rw [point_re];exact div_ne_zero (hx z) two_ne_zero
  second_ne z := by rw [point_re];exact div_ne_zero (hx z) two_ne_zero
  balance z := balance (h z)
  mirror z := mirror _ _ _ _ _
  plus z := (h z).plus _
  minus z := (h z).minus _

set_option maxHeartbeats 900000 in
theorem nonnegative (h : Valid M b a t) (hx : x ≠ 0) : ∀ G, 0 ≤ value M b a x t G := by
  let U := Set.Icc (0:ℝ) 1
  let s : U := ⟨0,le_rfl,zero_le_one⟩
  let e : U := ⟨1,zero_le_one,le_rfl⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hh : ∀ z : U, Valid M b a (z.val*t) := by
    intro z
    apply h.shorter
    rw [abs_mul,abs_of_nonneg z.property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) z.property.2
  have hs := strip continuous_const (continuous_const (y:=x)) (continuous_subtype_val.mul
    (continuous_const (y:=t))) hh (fun _ => hx)
  have hn := hs.nonnegative s (by simp [s]) e
  change ∀ G, 0 ≤ value M b a x ((1:ℝ)*t) G at hn
  rwa [one_mul] at hn

theorem contraction (ha : Continuous α) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ z, Valid M b (α z) (v z)) (hx : ∀ z, u z ≠ 0) (s : T) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ z in 𝓝 s, ∀ G : EndSpace M, G.trace=0 →
      paths (anisotropy (α z)) (point M b (α z) (u z) (v z))
          (value M b (α z) (u z) (v z)) (3*M) G ≤
        r * (factor M (anisotropy (α z)) (point M b (α z) (u z) (v z)) ^ (3*M) *
          value M b (α z) (u z) (v z) G) := by
  have hs := strip ha hu hv h hx
  exact (hs.identity s).near (hs.regular s) (hs.pure s) (hs.first_ne s)
    (nonnegative (h s) (hx s)) hs.angle hs.first hs.continuous (fun _ => form_smul _ _)

end XXZ.Step61.Site.Fusion.Spin.MetricForm.Line
end


