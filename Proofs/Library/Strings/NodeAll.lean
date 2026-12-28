import StringsIX.NodeCombined

/-! Eq. (Pconv) in probability for the actual chosen polynomials,
with no exclusion of resonant lengths or either parity. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable {c : Model}

open Prob
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {U : ℂ}


variable {d : ℂ}
def commonOpposite (c : Model) (m : ℕ → ℕ) [∀ L, Nonempty (Sector L (m L))] (b : ℝ) (d : ℂ) :=
  c.plain.oppositeMean m b d ∧ c.oppositeMean m b d ∧
    ∃ᶠ x in 𝓝[≠] c.b, (c.setB x).oppositeMean m b d

theorem strip.evaluated_mean (hs : c.strip)
    (hr : ∀ L, Rellich (Sector L (m L)))
    (hf : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hU : uniformBulk b z (Real.cos c.t))
    (ho : c.commonOpposite m b d)
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-Complex.I*c.t) ≠ 0) :
    Vanishing (c.sectorLaw m V b) (fun L i =>
      (c.withLength m L).product (f L i)*c.evaluated q L i -
      c.terminalMean b z (c.jSite - d)) := by
  have h : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L) :=
    fun L => (hf L).fixed c.hn
  choose V' f' q' hs' using fun L => select_angle (hr L) c.hn false 0 0
  have he : ∀ L, Fixed false L (m L) c.t 0 0 (V' L) (f' L) (q' L) :=
    fun L => (hs' L).fixed
  have hp : c.plain.strip := hs
  have H : c.ScaledMean m f (c.sectorLaw m V b) (c.jSite-d) :=
    hs.scaledMean_of_opposite h hν hν' ht hz (ho.2.1 V f q h)
  have H' : c.plain.ScaledMean m f' (c.plain.sectorLaw m V' b) (c.jSite-d) :=
    hp.scaledMean_of_opposite (V:=V') (q:=q') he hν hν' ht hz (ho.1 V' f' q' he)
  have hsum := c.free_rule hr hs hU he
    (hp.splitting (V:=V') (q:=q') he hν hν' ht hz H') hν hν' ht hz
  have hN := c.target_mean hs hU h (hs.splitting h hν hν' ht hz H) hν hν' ht hz hsum
  apply c.combined hf hs hn hN
  exact hs.differentiated hr h hν hν' ht hz hU hsum
    (by rw [sub_sub_cancel]; exact ho.2.2)

theorem strip.probability (hs : c.strip)
    (hr : ∀ L, Rellich (Sector L (m L)))
    (hf : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hU : uniformBulk b z (Real.cos c.t))
    (ho : c.commonOpposite m b d)
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-Complex.I*c.t) ≠ 0) :
    Tendsto (fun x : Sigma (fun L => Sector L (m L)) => c.evaluated q x.1 x.2)
      (large (c.sectorLaw m V b)) (𝓝 (c.terminalMean b z (c.jSite-d))) := by
  let T := c.terminalMean b z (c.jSite-d)
  let p := fun L i => (c.withLength m L).product (f L i)
  have h : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L) :=
    fun L => (hf L).fixed c.hn
  have h₁ : Tendsto (fun x : Sigma (fun L => Sector L (m L)) => p x.1 x.2)
      (large (c.sectorLaw m V b)) (𝓝 1) := by
    simpa only [p,sub_add_cancel,zero_add] using
      (hs.small_product h (hs.small_C h hν hν' ht hz).hc).prob.add_const 1
  have h₂ := (hs.evaluated_mean hr hf hν hν' ht hz hU ho hn).prob
  have ht' := (h₂.add_const T).div h₁ one_ne_zero
  rw [zero_add,div_one] at ht'
  refine ht'.congr' ?_
  filter_upwards [h₁.eventually_ne one_ne_zero] with x hx
  simp only [T,sub_add_cancel,p] at hx ⊢
  exact mul_div_cancel_left₀ _ hx

#print axioms strip.evaluated_mean
#print axioms strip.probability
end XXZ.StringsIX.Resonance.Model
end
