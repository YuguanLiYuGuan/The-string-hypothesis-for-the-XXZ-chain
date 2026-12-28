import ChronoStep

/-! Keep the last bond and direction fixed in the recursion. For two
specified configurations at most one directed hop has a nonzero entry. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass
namespace Chronology
open EventTimes

variable {L k : ℕ}

abbrev Labels (L k : ℕ) := Fin k → Fin L × Bool

def word (a : Labels L k) (t : Times k) : List (HopEvent L) :=
  List.ofFn fun j => ((a j).1, t j, (a j).2)

theorem word_succ (a : Labels L (k+1)) (t : Times (k+1)) :
    word a t = word (Fin.init a) (Fin.init t) ++
      [((a (Fin.last k)).1, t (Fin.last k), (a (Fin.last k)).2)] := by
  rw [word, List.ofFn_succ', List.concat_eq_append]
  rfl

def entry (b : ℝ) (x u : Bits L) (a : Fin L × Bool) : ℝ≥0∞ :=
  if IsHop (a.1,0,a.2) x u then ENNReal.ofReal b else 0

theorem entry_sum (b : ℝ) (x u : Bits L) :
    ∑ a, entry b x u a = ENNReal.ofReal (if ∃ i, HopAt i x u then b else 0) := by
  have hi (a : Fin L × Bool) (h : IsHop (a.1,0,a.2) x u) : HopAt a.1 x u :=
    (hopAt_iff_isHop _ _ _ 0).mpr ⟨_,h⟩
  split
  next h =>
    obtain ⟨i,hi'⟩ := h
    obtain ⟨d,hd⟩ := (hopAt_iff_isHop _ _ _ 0).mp hi'
    rw [Finset.sum_eq_single (i,d), entry, ite_eq_left hd]
    · rintro ⟨j,c⟩ _ hne
      apply ite_eq_right
      intro hc
      have hij := (hi (j,c) hc).unique hi'
      change j = i at hij
      subst j
      obtain ⟨m,hm,hmv⟩ := hd
      obtain ⟨n,hn,hnv⟩ := hc
      have hmn : m = n := Fin.ext (hm.symm.trans hn)
      subst n
      cases c <;> cases d
      · exact hne rfl
      · exact Bool.false_ne_true (hmv.1.1.symm.trans hnv.2.1.1)
      · exact Bool.false_ne_true (hnv.1.1.symm.trans hmv.2.1.1)
      · exact hne rfl
    · simp
  next h =>
    rw [ENNReal.ofReal_zero]
    exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun he => h ⟨_,hi a he⟩)

/-- For each label sequence, take the free evolution after the last hop
outside the sum over the possible configurations immediately before it. -/
def density (b z Δ : ℝ) (L : ℕ) :
    (n : ℕ) → ℝ → Bits L → Bits L → Labels L n → Times n → ℝ≥0∞
  | 0, T, x, y, _, _ =>
    ENNReal.ofReal (if x = y then Real.exp (T * diagonalEnergy b z Δ x) else 0)
  | n+1, T, x, y, a, t =>
    ENNReal.ofReal (Real.exp ((T-t (Fin.last n)) * diagonalEnergy b z Δ x)) *
      ∑ u : Bits L, entry b x u (a (Fin.last n)) *
        density b z Δ L n (t (Fin.last n)) u y (Fin.init a) (Fin.init t)

theorem density_measurable_joint (b z Δ : ℝ) (x y : Bits L) (a : Labels L k) :
    Measurable fun p : ℝ × Times k => density b z Δ L k p.1 x y a p.2 := by
  induction k generalizing x with
  | zero =>
    simp only [density]
    exact (Measurable.ite (MeasurableSet.const _)
      (measurable_fst.mul measurable_const).exp measurable_const).ennreal_ofReal
  | succ k ih =>
    have hm : Measurable fun p : ℝ × Times (k+1) => p.2 (Fin.last k) :=
      (measurable_pi_apply _).comp measurable_snd
    have hp : Measurable fun p : ℝ × Times (k+1) => (Fin.init p.2 : Times k) :=
      Measurable.of_eval fun i : Fin k => (measurable_pi_apply i.castSucc).comp measurable_snd
    simp only [density]
    refine (((measurable_fst.sub hm).mul measurable_const).exp.ennreal_ofReal).mul
      (Finset.measurable_sum _ fun u _ => measurable_const.mul ?_)
    exact (ih u (Fin.init a)).comp (hm.prodMk hp)

theorem density_measurable (b z Δ T : ℝ) (x y : Bits L) (a : Labels L k) :
    Measurable (density b z Δ L k T x y a) :=
  (density_measurable_joint b z Δ x y a).comp (measurable_const.prodMk measurable_id)

def allLabels (b z Δ : ℝ) (L k : ℕ) (T : ℝ) (x y : Bits L) (t : Times k) : ℝ≥0∞ :=
  ∑ a, density b z Δ L k T x y a t

theorem allLabels_measurable (b z Δ T : ℝ) (x y : Bits L) (k : ℕ) :
    Measurable (allLabels b z Δ L k T x y) :=
  Finset.measurable_sum _ fun a _ => density_measurable b z Δ T x y a

theorem allLabels_snoc (b z Δ T s : ℝ) (x y : Bits L) (t : Times k) :
    allLabels b z Δ L (k+1) T x y (Fin.snoc t s) =
      ENNReal.ofReal (Real.exp ((T-s) * diagonalEnergy b z Δ x)) *
        ∑ u : Bits L, ENNReal.ofReal (if ∃ i, HopAt i x u then b else 0) *
          allLabels b z Δ L k s u y t := by
  unfold allLabels
  rw [← (Fin.snocEquiv (fun _ : Fin (k+1) => Fin L × Bool)).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, density, Fin.snoc_last, Fin.init_snoc]
  simp_rw [← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ c : Fin L × Bool, ∑ u : Bits L, ∑ a : Labels L k,
        entry b x u c * density b z Δ L k s u y a t := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, entry_sum]

end Chronology

end XXZ.AnnalsGibbs.Original
