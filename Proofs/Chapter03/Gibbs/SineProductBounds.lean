import AnnalsGibbs.DVIIIOperator

/-! Lemma 3.1 for sine weights. Use the free-end Gibbs estimate and cut argument of EndpointCompact and GibbsTerminal. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Filter Real
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open PassNorm ScalarQuotient Inversion.Reorder Gibbs Gibbs.Bond
set_option maxHeartbeats 1700000
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
  {M : ℕ} {a x y : X → ℝ} {ρ : Z → Product.State} {C : ℝ}

theorem joint_decay (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, |y z| < a z) (hne : ∀ z, Real.sin (x z/2) ≠ 0)
    (hρ : Inversion.Reorder.Free ρ C) (s : X × Z) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ u in 𝓝 s, ∀ n r (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (a u.1) (pt (M+1) (a u.1) (x u.1) (y u.1))
        (order r n) i j
      freeNorm (ρ u.2) A + freeNorm (ρ u.2) Aᴴ ≤ B * exp (-γ*n) := by
  have hη : Continuous fun z => (a z : ℂ) := Complex.continuous_ofReal.comp ha
  have hv : Continuous fun z => pt (M+1) (a z) (x z) (y z) := by
    unfold pt
    fun_prop
  obtain ⟨R,e,hm,hf,he,hn⟩ := hρ.refresh s.2
  obtain ⟨H,hH⟩ := local_bound (M:=M) ha hx hy h hne s.1
  obtain ⟨B,γ,_,hγ,hs⟩ := local_sq (Nat.succ_pos M) ha hx hy h hne s.1
  exact ScalarQuotient.local_free_decay (s:=s) (ρ:=fun u => ρ u.2)
    (η:=fun u => (a u.1 : ℂ)) (v:=fun u => pt (M+1) (a u.1) (x u.1) (y u.1))
    (hη.comp continuous_fst).continuousAt (hv.comp continuous_fst).continuousAt
    ((pt_shifts (M+1) (a s.1) (y s.1) (hne s.1)).scalar_ne _)
    (fun n => ((hρ.continuous n).comp continuous_snd).continuousAt)
    hρ.pos (fun u => hρ.cut u.2) hm hf he hn (ScalarQuotient.uniform_entry hH.self_of_nhds) hγ hs.self_of_nhds

/-- The same constants work for every spectral point, every Gibbs
parameter, both orders, and both the observable and its adjoint. -/
theorem compact_decay [CompactSpace X] [CompactSpace Z]
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, |y z| < a z) (hne : ∀ z, Real.sin (x z/2) ≠ 0)
    (hρ : Inversion.Reorder.Free ρ C) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ z t n r (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (a z) (pt (M+1) (a z) (x z) (y z)) (order r n) i j
      freeNorm (ρ t) A + freeNorm (ρ t) Aᴴ ≤ B * exp (-γ*n) := by
  have hlocal := joint_decay (M:=M) ha hx hy h hne hρ
  obtain ⟨B,γ,hB,hγ,hP⟩ := Inversion.Reorder.compact_constants
    (P:=fun (u : X × Z) B γ => ∀ n r (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (a u.1) (pt (M+1) (a u.1) (x u.1) (y u.1))
        (order r n) i j
      freeNorm (ρ u.2) A + freeNorm (ρ u.2) Aᴴ ≤ B * exp (-γ*n))
    (fun _ _ _ _ _ hB hB' hγ h n r i j =>
      (h n r i j).trans (mul_le_mul hB' (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _)))
        (exp_pos _).le (hB.le.trans hB'))) hlocal
  exact ⟨B,γ,hB,hγ,fun z t => hP (z,t)⟩

variable [CompactSpace X] [CompactSpace Z]

theorem compact_operator (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, |y z| < a z) (hne : ∀ z, Real.sin (x z/2) ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, ∀ (n : ℕ) (p : Equiv.Perm (Fin n))
      (i j r v : Fin (M+2)) (k l : Product.ScalarQuotient.Coord (M+1)),
      let η := (a z : ℂ)
      let w := pt (M+1) (a z) (x z) (y z)
      ‖Product.U M η w p i j r v‖ + ‖Product.ScalarQuotient.entry (M+1) η w p k l‖ ≤ B := by
  obtain ⟨H,hH,hb⟩ := uniform_U (M:=M) (η:=fun z => (a z : ℂ))
    (v:=fun z => pt (M+1) (a z) (x z) (y z)) (local_bound (M:=M) ha hx hy h hne)
  refine ⟨H+2*H,by positivity,fun z n p i j r v k l => ?_⟩
  exact add_le_add (hb z n p i j r v) (Product.ScalarQuotient.norm_entry p (hb z n p) k l)

theorem interval_decay {ρ : Z → Product.State}
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ t, |y t| < a t) (hne : ∀ t, Real.sin (x t/2) ≠ 0)
    (hρ : Free ρ C) (hs : ∀ z n, (ρ z n * (ρ z n)ᴴ).trace.re = 1) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ t z (l d k : ℕ) (r o : Bool) (i j : Coord (M+1)),
      let A := ScalarQuotient.entry (M+1) (a t) (pt (M+1) (a t) (x t) (y t)) (order o d) i j
      freeNorm (ρ z) (insertAt r l k A) + freeNorm (ρ z) (insertAt r l k A)ᴴ ≤
        B * Real.exp (-γ*d) := by
  obtain ⟨B,γ,hB,hγ,hP⟩ := Sine.compact_decay (M:=M) ha hx hy h hne hρ
  refine ⟨C*B,γ,mul_pos hρ.pos hB,hγ,?_⟩
  intro t z l d k r o i j
  dsimp only
  have hi := subinterval hρ.pos (hρ.cut z) (hs z) r l k (d:=d)
  have hadj (A : Physical d) : (insertAt r l k A)ᴴ = insertAt r l k Aᴴ := by
    simp only [insertAt, join_adjoint, conjTranspose_one]
  rw [hadj, mul_assoc]
  refine (add_le_add (hi _) (hi _)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hP t z d o i j) hρ.pos.le

variable {coupling z Δ : Z → ℝ} {r : X → ℝ}

theorem sine_bounds (hb : Continuous coupling) (hz : Continuous z) (hΔ : Continuous Δ)
    (ha : Continuous a) (hx : Continuous r) (hy : Continuous y)
    (hs : ∀ t, |y t| < a t) (hne : ∀ t, Real.sin (r t/2) ≠ 0) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ t,
      let η := (a t : ℂ)
      let v := pt (M+1) (a t) (r t) (y t)
      (∀ n (x y : Bits n) (c : ℂ), action (M+1) η v x y (c • 1) =
        ((1 : Physical n) x y) • (c • (1:EndSpace (M+1)))) ∧
      (∀ n (p : Equiv.Perm (Fin n)) (i j k l : Fin (M+2)) (u w : Coord (M+1)),
        ‖Product.U M η v p i j k l‖ + ‖ScalarQuotient.entry (M+1) η v p u w‖ ≤ C) ∧
      ∀ s (l d k : ℕ) (dir o : Bool) (i j : Coord (M+1)),
        let A := ScalarQuotient.entry (M+1) η v (order o d) i j
        let R := root (freeExponent (coupling s) (z s) (Δ s))
        freeNorm R (insertAt dir l k A) + freeNorm R (insertAt dir l k A)ᴴ ≤
          C * Real.exp (-γ*d) := by
  obtain ⟨B,hB,hu⟩ := compact_operator (M:=M) ha hx hy hs hne
  obtain ⟨K,hK⟩ := free_actual hb hz hΔ
  have htr : ∀ s n, (root (freeExponent (coupling s) (z s) (Δ s)) n *
      (root (freeExponent (coupling s) (z s) (Δ s)) n)ᴴ).trace.re = 1 := by
    intro s n
    rw [root_eq _ (free_self _ _ _ _), state_trace (free_self _ _ _ _)]
  obtain ⟨F,γ,hF,hγ,hf⟩ := interval_decay (M:=M) ha hx hy hs hne hK htr
  refine ⟨max B F,γ,hB.trans_le (le_max_left _ _),hγ,fun t => ⟨?_,?_,?_⟩⟩
  · exact fun _ X Y c => scalar_invariant ((pt_shifts (M+1) (a t) (y t) (hne t)).scalar_ne (M+1)) X Y c
  · exact fun n p i j k l u w => (hu t n p i j k l u w).trans (le_max_left _ _)
  · exact fun s l d k dir o i j => (hf t s l d k dir o i j).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

#print axioms joint_decay
#print axioms compact_decay
#print axioms compact_operator
#print axioms interval_decay
#print axioms sine_bounds
end XXZ.AnnalsGibbs.Product.Sine
end