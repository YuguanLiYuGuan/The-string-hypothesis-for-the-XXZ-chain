import XXZ.PhaseThreeRadiusSigns
import XXZ.PhaseThreeRadiusGram

/-! StepElevenFinal for the actual integral Gram polynomial.
Approach the real anchor on the sequence of physical frames selected
in the fixed-parameter argument. There is no need to impose an energy
ordering or to assume simplicity at any complex parameter. -/
noncomputable section
open Filter Polynomial Complex
open scoped Topology
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step61.Fixed.Comparison Step61.Fixed.Anchor
open FusionPhysicalFrozenShift
variable {n : ℕ} {b : ℂ}

private theorem endpoint_bound {p : ℕ → Line n} (s : Sheet p)
    (j : Fin (2*n)) (he : evenRow j = true) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ‖endScaled s.shape j (p i)‖ ≤ C := by
  apply endScaled_bound (top := s.top) (B := s.B j) s.area he
    (ShapeData.parity s.data s.total j he) s.small (fun h => (s.stop j h).2)
  · intro hj
    let S := {z : ℂ | Tendsto (fun i => (p i).q ^ (-(H s.shape j:ℤ)) *
        Fused.value (p i) (j.val+1) z)
        atTop (𝓝 (z^(2*n-H s.shape j)*(s.B j).eval z))}
    exact ⟨S,Set.infinite_iff_frequently_cofinite.mpr (s.low j hj).frequently,
      fun _ hz => hz⟩
  · intro hj
    apply Fused.high s.germ s.small s.nz
    intro k
    by_contra! hk
    have e := s.live.mpr ((height_iff (f := s.f) j.val).mpr ⟨k,by omega⟩)
    omega

private theorem tiny {β : ℝ} (hβ : 0 < β) {p : ℕ → Frame n} (hp : Tendsto (fun i => (p i).q) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ‖(p i).q‖ ≤ β := by
  have ht := hp.norm.eventually_lt_const (show ‖(0:ℂ)‖ < β by rwa [norm_zero])
  exact ht.mono fun _ he => he.le

theorem RowComparison.distinct (c : RowComparison n b) (hb : ‖exp (-b)‖ ≤ 1/4294967296)
    (h : Sheet.separates n) :
    ∃ Q : Word n → ℂ[X], Function.Injective Q ∧ ∀ i, PhysicalLine n b (Q i) := by
  obtain ⟨p,hp,⟨s⟩⟩ := actual_sheets n
  obtain ⟨φ,r,a,hφ,hr,ha,_⟩ := endpoint_selection (fun j => (s j).shape) p
    (fun j => endpoint_bound (s j))
  have hsep : ∀ᶠ i in atTop, ∀ j k, Joined b ((p (φ i)).line j) ((p (φ i)).line k) →
      j = k := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    by_cases e : j = k
    · exact Eventually.of_forall fun _ _ => e
    by_contra bad
    obtain ⟨ψ,hψ,hw⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
    have tend := hφ.tendsto_atTop.comp hψ
    let u (j : Word n) := restrictSheet (s j) tend
    have read (j : Word n) : Read (u j) (r j) :=
      fun l hl => (hr j l hl).comp hψ
    exact c.separated hb h (fun i => (not_imp.mp (hw i)).1)
      (read j) (read k) ((ha j).comp hψ)
      (fun i eq => e ((p (φ (ψ i))).baxter_injective eq))
  have ht := hφ.tendsto_atTop.eventually (tiny (by norm_num : 0 < (1:ℝ)/2^188) hp)
  obtain ⟨i,hi,hi'⟩ := (ht.and hsep).exists
  exact distinct_of_frame hb (p (φ i)) hi hi'

theorem RowComparison.eval_ne (c : RowComparison n b) (hb : ‖exp (-b)‖ ≤ 1/4294967296)
    (h : Sheet.separates n) :
    (polyC (xxzPoly n)).eval (2*cosh b) ≠ 0 := by
  obtain ⟨Q,hi,hl⟩ := c.distinct hb h
  exact eval_ne_of_lines (hb.trans_lt (by norm_num)) Q hi hl

theorem radiusBound_of_rows (h : ∀ n : ℕ, 2 ≤ n → Sheet.separates n)
    (rows : ∀ n : ℕ, 2 ≤ n → ∀ b : ℂ, ‖exp (-b)‖ ≤ 1/4294967296 → RowComparison n b) :
    RadiusBound := by
  intro n hn x hx
  by_contra! bad
  obtain ⟨η,hs,he⟩ := outer_parameter (xxzPoly_noReal n x hx) bad.le
  exact (rows n hn η hs).eval_ne hs (h n hn)
    (he.symm ▸ (isRoot_of_mem_roots hx : (polyC (xxzPoly n)).eval x = 0))

end XXZ.Arithmetic.Exterior
