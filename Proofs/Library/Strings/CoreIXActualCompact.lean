import StringsIX.CoreIXActualBlock

/-! A single bound for the interior matrix products on compact subsets
of the spectral strip. The spin variables b, z and Δ stay fixed. The
diagonal similarity coefficients are independent of the spectral point. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

open Terminal
variable {c : Model} {K : Set ℂ}

theorem compact_interior (hc : c.p.Coprime c.s) (hk : IsCompact K)
    (hs : K ⊆ c.returnRegion) (b z Δ : ℝ) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ u ∈ K, ∀ n (r : Bool) (i j : c.Core),
      Control (rootAt b z Δ) ((c.returnModel u).coreRow (order r n) i j)
        B (B*Real.exp (-δ*n)) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let x := fun u : K => (c.returnModel u).w.re
  let y := fun u : K => (c.returnModel u).w.im - Real.pi
  have hw (u : K) : (c.returnModel u).w = (u:ℂ) := c.returnModel_w (hs u.property).1
  have hx : Continuous x := by
    simp only [x,hw]
    exact continuous_re.comp continuous_subtype_val
  have hy : Continuous y := by
    simp only [y,hw]
    exact (continuous_im.comp continuous_subtype_val).sub continuous_const
  have ha (u : K) : PassNorm.Admissible (c.s-2+1) (Gauge.pick c.p) c.t (y u) :=
    (c.returnModel_strip hc (hs u.property)).angle
  have hn (u : K) : x u ≠ 0 := (c.returnModel u).hw
  have he : (((c.s-2:ℕ):ℝ)+2)*c.t = c.p*Real.pi := by rw [add_mul,c.fixed_length]
  obtain ⟨D,hD,hcoef⟩ := c.coefficient_bound
  obtain ⟨R,hR,hr⟩ := Terminal.row_bound (M:=c.s-2) he hx hy ha hn
  obtain ⟨C,g,hC,hg,hd⟩ := free_decay_last (M:=c.s-2) he
    (show Continuous (fun _ : Unit => b) from continuous_const)
    (show Continuous (fun _ : Unit => z) from continuous_const)
    (show Continuous (fun _ : Unit => Δ) from continuous_const) hx hy ha hn
  refine ⟨D*(R+C),g,by positivity,hg,?_⟩
  intro u hu n r i j
  let d := c.returnModel u
  let A := d.unitRow (order r n) i j
  have hA : ‖A‖ ≤ R := hr ⟨u,hu⟩ n (order r n) i j
  have hdec : freeNorm (rootAt b z Δ) A + freeNorm (rootAt b z Δ) Aᴴ ≤
      C * Real.exp (-g*n) := hd ⟨u,hu⟩ () n r i j
  obtain ⟨v,hv,heq⟩ := normalized_interior (c:=d) hc i j
  have hV : ‖v‖ ≤ D := hv.le.trans (hcoef i j)
  change Control (rootAt b z Δ) (d.coreRow (order r n) i j) (D*(R+C)) (D*(R+C)*Real.exp (-g*n))
  rw [heq]
  have hW : freeNorm (rootAt b z Δ) (v • A) + freeNorm (rootAt b z Δ) (v • A)ᴴ ≤
      D*(R+C)*Real.exp (-g*n) := by
    rw [Matrix.conjTranspose_smul,freeNorm_smul,freeNorm_smul,norm_star,← mul_add,mul_assoc D]
    refine mul_le_mul hV (hdec.trans ?_)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hD.le
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR.le) (Real.exp_pos _).le
  refine ⟨?_,(le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hW,
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hW⟩
  rw [norm_smul]
  exact mul_le_mul hV (hA.trans (le_add_of_nonneg_right hC.le)) (norm_nonneg _) hD.le

private theorem compact_letter {ι : Type} [Finite ι] (hk : IsCompact K)
    (A : ι → ℂ → Physical 1) (h : ∀ i u, u ∈ K → ∀ x y,
      AnalyticAt ℂ (fun v => A i v x y) u) :
    ∃ D : ℝ, 0 < D ∧ ∀ u ∈ K, ∀ i, ‖A i u‖ ≤ D := by
  have he (i : ι) : ContinuousOn (A i) K := fun u hu =>
    ContinuousAt.continuousWithinAt (continuousAt_pi' fun x => continuousAt_pi'
      fun y => (h i u hu x y).continuousAt)
  choose d hd using fun i => (hk.image_of_continuousOn (he i).norm).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range d).bddAbove
  refine ⟨|B|+1,by positivity,fun u hu i => ?_⟩
  exact le_trans (hd i (Set.mem_image_of_mem _ hu)) ((hB (Set.mem_range_self i)).trans
    ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)))

theorem compact_letters (hk : IsCompact K) (hs : K ⊆ c.returnRegion) (a r : Bool) :
    ∃ D : ℝ, 0 < D ∧ ∀ u ∈ K,
      ‖(c.returnModel u).localOps r a 0‖ ≤ D ∧
      (∀ i, ‖(c.returnModel u).depart a r i‖ ≤ D) ∧
      (∀ i, ‖(c.returnModel u).arrive a r i‖ ≤ D) := by
  obtain ⟨P,hP,hp⟩ := compact_letter hk
    (fun (_ : Unit) u => (c.returnModel u).localOps r a 0)
    (fun _ _ hu x y => c.O_analytic (hs hu).1 a 1 (words (order r 1) x) (words (order r 1) y))
  obtain ⟨R,hR,hr⟩ := compact_letter hk
    (fun (i : c.Core) u => (c.returnModel u).depart a r i)
    (fun i _ hu x y => c.local_deriv_analytic (hs hu).1 (atOne r x y) (c.terminal a) (c.enter i))
  obtain ⟨S,hS,ht⟩ := compact_letter hk
    (fun (i : c.Core) u => (c.returnModel u).arrive a r i)
    (fun i _ hu x y => c.local_origin_analytic (hs hu).1 (atOne r x y) (c.enter i) (c.terminal a))
  refine ⟨P+R+S,by positivity,fun u hu => ?_⟩
  exact ⟨(hp u hu ()).trans (by linarith),fun i => (hr u hu i).trans (by linarith),
    fun i => (ht u hu i).trans (by linarith)⟩

#print axioms XXZ.StringsIX.Resonance.Model.compact_interior
#print axioms XXZ.StringsIX.Resonance.Model.compact_letters
end XXZ.StringsIX.Resonance.Model
end
