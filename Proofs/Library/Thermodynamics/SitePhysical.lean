import XXZ.PhaseFourSiteMoving

/-! Resolve §4, on the ordered shifts. Use the actual transfer
intertwiner. Simplicity needs to be checked only on a sequence
of imaginary parameters at each generic imaginary tuple. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Fixed.Comparison
  Step60.Free.Reflection Bethe

abbrev ShiftOps (n : ℕ) := ℂ × Shifts (2*n) → Var n 0 → Sq n ℂ

variable {n m d : ℕ} {M : ShiftOps n} {θ : Shifts (2*n)}

structure Test (m d : ℕ) (θ : Shifts (2*n)) (M : ShiftOps n) where
  z : ℕ → ℂ
  x : ℕ → Word n → Values n 0
  v : ℕ → Word n → Word n → ℂ
  near : Tendsto z atTop (𝓝[≠] angle d m)
  imaginary : ∀ i, conj (z i) = -z i
  norm : ∀ i k, ‖v i k‖ = 1
  solution : ∀ i k, mapCoeff n (cosh (z i)) (x i k) = fcSiteCoordinates n θ
  eigen : ∀ i k j, M (z i,θ) j *ᵥ v i k = unscaled n (δ m (z i)) (x i k) j • v i k
  distinct : ∀ i j k, j ≠ k → ∃ u a b : ℂ, conj u = -u ∧ a ≠ b ∧
    inhomogeneousSectorTransfer (2*n) n (z i) θ u *ᵥ v i j = a • v i j ∧
    inhomogeneousSectorTransfer (2*n) n (z i) θ u *ᵥ v i k = b • v i k

theorem Test.basis (h : Test m d θ M) (hm : 2 ≤ m) (hd : d.Coprime m)
    {Y : ℂ → Sq n ℂ} (hc : ContinuousAt Y (angle d m))
    (hy : Separates (Y (angle d m)))
    (he : ∀ᶠ z in 𝓝 (angle d m), Separates (Y z) ∧ (conj z = -z → ∀ u, conj u = -u →
      Y z * inhomogeneousSectorTransfer (2*n) n z θ u =
        (inhomogeneousSectorTransfer (2*n) n z θ u)ᴴ * Y z)) :
    Nonempty (Samples m d (fcSiteCoordinates n θ) (fun q => M (q.1,θ))) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (h.near.eventually
    ((he.filter_mono nhdsWithin_le_nhds).and (Jac.delta_event hm hd)))
  let z := fun i => h.z (i+a)
  let v := fun i => h.v (i+a)
  have ht : Tendsto z atTop (𝓝[≠] angle d m) := h.near.comp (tendsto_add_atTop_nat a)
  have hv : ∀ i k, ‖v i k‖ = 1 := fun i => h.norm _
  have hh (i j k) (hne : j ≠ k) : star (v i j) ⬝ᵥ (Y (z i) *ᵥ (v i k)) = 0 := by
    obtain ⟨u,c,b,hu,hne',hj,hk⟩ := h.distinct (i+a) j k hne
    obtain ⟨hy',hY⟩ := (ha (i+a) (Nat.le_add_left _ _)).1
    exact inner_zero hy' (hY (h.imaginary _) u hu)
      (norm_ne_zero_iff.mp ((hv i j).trans_ne one_ne_zero)) hj hk hne'
  obtain ⟨φ,b,hφ,hw⟩ := bound_subseq
    (hc.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)) hy hv hh
  refine ⟨⟨z ∘ φ,fun i => columns (v (φ i)),fun i => h.x (φ i+a),b,ht.comp hφ,
    fun i => (ha _ (Nat.le_add_left a (φ i))).2.1,
    fun i => (hw i).1,fun i => (hw i).2,fun _ => h.solution _,?_⟩⟩
  intro i j
  ext k l
  rw [mul_diagonal]
  exact (congrFun (h.eigen (φ i+a) l j) k).trans (mul_comm _ _)

theorem physical_subseq (M : ShiftOps n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∀ᶠ θ in 𝓝 0, Imaginary θ → Nonempty (Test m d θ M) → ∀ j : Var n 0,
      ∃ z : ℕ → ℂ, Tendsto z atTop (𝓝[≠] angle d m) ∧ ∃ a : Sq n ℂ,
      Tendsto (fun i => M (z i,θ) j) atTop (𝓝 a) := by
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  filter_upwards [Moving.uniform (2*n) n hs] with θ hθ hi ht j
  obtain ⟨Y,hc,hy,he⟩ := hθ hi
  obtain ⟨h⟩ := ht
  obtain ⟨b⟩ := h.basis hm hd hc hy he
  exact b.subseq hm hd j

end XXZ.Step61.Site

end
