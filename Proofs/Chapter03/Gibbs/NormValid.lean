import AnnalsGibbs.NormRecover

/-! Uniformity in length for the actual word, assuming just a one-site
change of basis that makes the normalized auxiliary product unitary. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Step61.Site.Fusion.Spin.Exchange Line
variable {a x t : ℝ} {b : Bool}

def rad (m : ℕ) (a t : ℝ) := matrix m m (anisotropy a) (anisotropy t)

theorem valid_strip (h : Valid m b a t) (hx : x ≠ 0) :
    Strip m (fun _ : Unit => anisotropy a) (fun _ => point m b a x t)
      (fun _ => point m b a x (-t)) (parity b) (fun _ => density m b a) :=
  strip continuous_const continuous_const continuous_const (fun _ => h) (fun _ => hx)

theorem valid_unit (h : Valid m b a t) : IsUnit (rad m a t) := by
  have hs := (valid_strip h one_ne_zero).unit ()
  simp only [delta] at hs
  exact hs

theorem valid_form (h : Valid m b a t) (hx : x ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (G : EndSpace m) i j,
      ‖G i j‖^2 ≤ c * (pairing (rad m a t) (auxAdj (density m b a) G) G).re := by
  have hs := valid_strip h hx
  have hc₀ := hs.continuous.comp ((show Continuous (fun _ : EndSpace m => ()) from continuous_const).prodMk continuous_id)
  have hc : Continuous (fun G : EndSpace m => value m b a x t G) := hc₀
  have hp (G : EndSpace m) (hG : G ≠ 0) : 0 < value m b a x t G :=
    (hs.identity ()).positive (hs.regular ()) (hs.pure ()) (hs.first_ne ())
      (nonnegative h hx) hG
  obtain ⟨c,hc',he⟩ := field_coercive _ hc (form_smul _ _) hp
  refine ⟨c/(m+1:ℝ),by positivity, fun G i j => (he G i j).trans_eq ?_⟩
  unfold Line.value form rad
  rw [delta]
  ring

theorem bound_of_metric {M : ℕ} (h : Valid (M+1) b a t) (hx : x ≠ 0)
    {C : PairMatrix (M+1) (M+1)}
    (hC : Metric C (anisotropy a) (point (M+1) b a x t) (point (M+1) b a x (-t))) :
    ∃ H : ℝ, ∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (i j c d : Fin (M+2)),
      ‖U M (anisotropy a) (point (M+1) b a x t) p i j c d‖ ≤ H := by
  have hs := valid_strip h hx
  have ht := hC.identity (valid_unit h) (hs.nonzero ()) (hs.pure ()) (hs.second_ne ())
    (by rw [delta]; rfl) (hs.balance ()) (hs.mirror ())
  obtain ⟨K,hK,he⟩ := valid_form h hx
  let J₀ := J C (density (M+1) b a) (rad (M+1) a t)
  have hp (Z : EndSpace (M+1)) (i j : Fin (M+2)) :
      ‖Z i j‖^2 ≤ K * (J₀ Z Z).trace.re := by
    unfold J₀
    rw [J_trace hC.unit]
    exact he Z i j
  let r := fun q : Fin (M+2) × Fin (M+2) =>
    let Z : EndSpace (M+1) := Matrix.single q.1 q.2 1
    Real.sqrt (K * (Fintype.card (DoubleIndex (M+1) (M+1)) * ‖J₀ Z Z‖))
  obtain ⟨H,hH⟩ := (Set.finite_range r).bddAbove
  refine ⟨H, fun n p i j c d => ?_⟩
  exact (ht.coordinate (J_linear hC.unit) (Matrix.single i j 1) hK hp p c d).trans
    (hH (Set.mem_range_self (i,j)))

#print axioms bound_of_metric
end XXZ.AnnalsGibbs.Product.PassNorm
end
