import AnnalsGibbs.PVIIIProbability

/-! The set of v with ζ = 2v + Dη in the prescribed strip is open.
For each of its compact subsets, choose a compact neighbourhood there
and use its interior for the holomorphic estimates. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {α φ δ : ℝ} {m : ℕ → ℕ} {M : ℕ} {b : Bool} {K : Set ℂ}

def height (M : ℕ) (b : Bool) (α : ℝ) (v : ℂ) :=
  2*v.im + (M+2:ℝ)*α - phase b

def strip (M : ℕ) (b : Bool) (α δ : ℝ) :=
  {v : ℂ | v.re ≠ 0 ∧ |height M b α v| < δ}

theorem strip_open (M : ℕ) (b : Bool) (α δ : ℝ) : IsOpen (strip M b α δ) := by
  have hc : Continuous (height M b α) := by unfold height; fun_prop
  exact (isOpen_ne_fun Complex.continuous_re continuous_const).inter
    (isOpen_lt hc.abs continuous_const)

theorem recover_point (M : ℕ) (b : Bool) (α : ℝ) (v : ℂ) :
    point (M+1) b α (2*v.re) (height M b α v) = v := by
  apply Complex.ext <;> simp [point,height,anisotropy]
  ring

theorem compact_cover (hk : IsCompact K) (hs : K ⊆ strip M b α δ) :
    ∃ W : Set ℂ, IsCompact W ∧ K ⊆ interior W ∧ W ⊆ strip M b α δ ∧
      Covered M b α (fun s : W => 2*s.val.re) (fun s => height M b α s.val) (interior W) := by
  obtain ⟨W,hw,hk',hs'⟩ := exists_compact_between hk (strip_open M b α δ) hs
  exact ⟨W,hw,hk',hs',fun v hv => ⟨⟨v,interior_subset hv⟩,recover_point M b α v⟩⟩

theorem sinh_ne
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*α) * Real.sin (((M+2-k:ℕ):ℝ)*α)) :
    sinh (grid α).η ≠ 0 := by
  have h := hp 1 one_pos (Nat.succ_pos _)
  rw [coordinates,anisotropy,Complex.sinh_mul_I,← Complex.ofReal_sin]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
  intro e
  simp [e] at h

def Realization (α φ : ℝ) {m : ℕ → ℕ} (B : Ends.Bases m) (τ : Ends.Values m) : Prop :=
  Lines α φ B τ ∧ (∀ᶠ L in atTop, ∀ i,
    reduced (Real.cos α) 0 0 φ true L *ᵥ ofLp (liftVector (B L i)) =
      ((energy α φ (liftVector (B L i)) : ℝ):ℂ) • ofLp (liftVector (B L i))) ∧
  ∀ L i, ∀ v : ℂ, v.re ≠ 0 → ∀ n,
    op (pMatrix L n (anisotropy α) v φ) (liftVector (B L i)) =
      P α φ L (n+1) (τ L i) v • liftVector (B L i)

theorem realization (α φ : ℝ) (m : ℕ → ℕ) (hc : sinh (grid α).η ≠ 0) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Realization α φ B τ := by
  obtain ⟨B,τ,hB⟩ := lines α φ m
  exact ⟨B,τ,hB,energy_on_basis hc hB,fun L i _ hv n => p_eigen hv (hB L i).1 n⟩

theorem on_strip (φ coupling : ℝ) (hm : ∀ L, m L ≤ L) (hint : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (phase b) * Real.sin (k*α) * Real.sin (((M+2-k:ℕ):ℝ)*α))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*α-j*Real.pi|) :
    ∃ B : Ends.Bases m, ∃ τ : Ends.Values m, Realization α φ B τ ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ strip M b α δ →
      ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ strip M b α δ ∧
        (∃ C : ℝ, ∀ v ∈ U, ∀ L θ, ‖pMatrix L (M+1) (anisotropy α) v θ‖ ≤ C) ∧
        (∃ γ : ℝ, Control (prob α φ coupling B)
          (fun L i v => P α φ L (M+2) (τ L i) v - 1) U γ) ∧
        ∀ q : ℕ, (M+2:ℝ)*α = q*Real.pi → ∃ γ : ℝ,
          Control (prob α φ coupling B) (fun L i => X α φ L M (τ L i)) U γ := by
  have hη := sinh_ne hp
  obtain ⟨B,τ,hB⟩ := realization α φ m hη
  refine ⟨B,τ,hB,?_⟩
  intro K hk hs
  obtain ⟨W,hw,hk',hs',hc⟩ := compact_cover hk hs
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let r := fun s : W => 2*s.val.re
  let y := fun s : W => height M b α s.val
  have hr : Continuous r := by unfold r; fun_prop
  have hy : Continuous y := by unfold y height; fun_prop
  have hne (s : W) : r s ≠ 0 := mul_ne_zero two_ne_zero (hs' s.property).1
  have had (s : W) : Admissible (M+1) b α (y s) :=
    admissible_width (Nat.succ_pos M) hp hd (hs' s.property).2
  obtain ⟨C,hC⟩ := operator_bound (continuous_const (y:=α)) hr hy had hne
  refine ⟨interior W,isOpen_interior,hk',interior_subset.trans hs',⟨C,?_⟩,
    probability coupling hm hint hη hr hy had hne isOpen_interior hc hB.1,?_⟩
  · intro v hv
    obtain ⟨s,rfl⟩ := hc v hv
    exact hC s
  intro q hq
  exact short_probability hq coupling hm hint hη hr hy had hne isOpen_interior hc hB.1

#print axioms recover_point
#print axioms compact_cover
#print axioms realization
#print axioms on_strip
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
