import AnnalsGibbs.CollapseStrict

/-! Uniform exponential decay in scalar quotient coordinates. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Finset Filter
open scoped Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm Paper117B.Periodic
set_option maxHeartbeats 1750000
variable {m M n : ℕ} {η v : ℂ} {b : Bool} {a t x : ℝ}

theorem bound_units {T : Type} [TopologicalSpace T] {Q : T → EndSpace m → ℝ}
    (hc : Continuous (fun p : T × EndSpace m => Q p.1 p.2)) (s : T) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ z in 𝓝 s, ∀ j, Q z (residue (unit j)) ≤ D := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun j : Coord m => Q s (residue (unit j)))).bddAbove
  let D := |K|+1
  have hD : 0 < D := by unfold D;positivity
  have hd (j : Coord m) : ∀ᶠ z in 𝓝 s, Q z (residue (unit j)) < D := by
    have hcont : Continuous (fun z => Q z (residue (unit j))) :=
      hc.comp (show Continuous (fun z : T => (z,residue (unit j))) from
        continuous_id.prodMk continuous_const)
    exact hcont.continuousAt.eventually (gt_mem_nhds
      (lt_add_of_le_of_pos ((hK (Set.mem_range_self j)).trans (le_abs_self K)) one_pos))
  exact ⟨D,hD,(eventually_all.mpr hd).mono fun _ h j => (h j).le⟩

theorem local_meanSq {T : Type} [TopologicalSpace T] {α u y : T → ℝ}
    (ha : Continuous α) (hu : Continuous u) (hy : Continuous y)
    (h : ∀ z, Admissible m b (α z) (y z)) (hx : ∀ z, u z ≠ 0) (s : T) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ z in 𝓝 s, ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord m),
      meanSq (entry m (anisotropy (α z)) (point m b (α z) (u z) (y z)) p i j)
        ≤ B * Real.exp (-γ*n) := by
  let Q (z : T) := value m b (α z) (u z) (y z)
  let η (z : T) := anisotropy (α z)
  let v (z : T) := point m b (α z) (u z) (y z)
  have hη : Continuous η := by unfold η anisotropy;fun_prop
  have hv : Continuous v := by unfold v point anisotropy;fun_prop
  have hc := Admissible.value_cont ha hy u h
  have hQ : ∀ z (c : ℂ) G, Q z (c • G) = ‖c‖^2*Q z G := fun _ => form_smul _ _
  obtain ⟨C,hC,hnear⟩ := field_near Q s hc hQ ((h s).value_pos (hx s))
  have hs := h s
  obtain ⟨r,hr,hr',he⟩ := near_ratio hη hv hc hQ
    (Recovery.strip_strict hs.size hs.positive (hx s) hs.shifted)
  obtain ⟨B,γ,hB,hγ,hg⟩ := geometric_blocks (N:=3*m) hr hr' (by have := hs.size;omega)
  obtain ⟨D,hD,hd⟩ := bound_units (Q:=Q) hc s
  refine ⟨(4*C+1)*D*B,γ,by positivity,hγ,?_⟩
  filter_upwards [hnear,he,hd] with z hz hb hunit n p i j
  have hf := factor_pos (η:=η z) (v:=v z) m (show (η z).re = 0 by simp [η,anisotropy])
    (Admissible.real_ne m b (α z) (y z) (hx z))
  have hw := (one_site (h z) (hx z)).blocks hs.size hr hb n (residue (unit j)) (residue_trace _)
  refine (entry_bound hz p i j).trans ?_
  apply (div_le_iff₀ (pow_pos hf n)).mpr
  have ht := hw.trans (mul_le_mul_of_nonneg_left (hunit j)
    (mul_nonneg (pow_nonneg hr _) (pow_nonneg hf.le _)))
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hg n) (pow_nonneg hf.le _)) hD.le)
  refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 4*C)).trans ?_
  refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans_eq ?_
  change _ = _ * (factor m (η z) (v z))^n
  ring

theorem actual_meanSq (h : Admissible m b a t) (hx : x ≠ 0) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ n (p : Equiv.Perm (Fin n)) (i j : Coord m),
      meanSq (entry m (anisotropy a) (point m b a x t) p i j) ≤ B * Real.exp (-γ*n) := by
  obtain ⟨B,γ,hB,hγ,he⟩ := local_meanSq continuous_const continuous_const continuous_const
    (fun _ : Unit => h) (fun _ => hx) ()
  exact ⟨B,γ,hB,hγ,he.self_of_nhds⟩

#print axioms bound_units
#print axioms local_meanSq
#print axioms actual_meanSq
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
