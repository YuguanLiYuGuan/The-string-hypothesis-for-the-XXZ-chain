import StringsIX.NodeOff
import StringsIX.NodeClose

/-! The whole nonresonant implication eq:split => eq:Pconv.  The selection
can be made in advance.  No assumptions on moving zeros or angle-dependent
bases and no stability of the frame under a change in the physical ends. -/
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

open MeasureTheory
open scoped Filter

def ScaledMean (c : Model) (m : ℕ → ℕ) (f : Ends.Values m)
    (w : Weights (fun L => Sector L (m L))) (U : ℂ) :=
  Vanishing w (fun L i => (c.withLength m L).auxU (f L i)/(c.multiplicity*(L:ℂ)) - U)

theorem strip.splitting (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hu : c.ScaledMean m f (c.sectorLaw m V b) U) :
    c.Splitting m f (c.sectorLaw m V b) U :=
  c.split_C hf (hs.small_C hf hν hν' ht hz) hu

theorem regular_first (c : Model) {a : c.QVec} {w : ℂ} (ha : c.RegularAt a w) :
    c.poly a (w-Complex.I*c.t) ≠ 0 := by
  have hh := ha 0 (Nat.zero_le _)
  rw [Nat.cast_zero,mul_zero,zero_sub,neg_one_mul,←sub_eq_add_neg] at hh
  exact hh

theorem regular_lengths (c : Model)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (μ : Measure ℂ) [NullSingletonClass μ] :
    ∀ᵐ w ∂μ, ∀ L i, (c.withLength m L).poly (q L i) (w-Complex.I*c.t) ≠ 0 := by
  rw [ae_all_iff]
  intro L
  filter_upwards [(c.withLength m L).regular_ae (V:=V L) (f:=f L) (a:=q L) (hf L) μ]
    with w hw i
  exact (c.withLength m L).regular_first (hw i)

private theorem restrict_probability {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    {w : Weights ι} {p d : ∀ L, ι L → ℂ} {t : ℕ → ℂ} {X : ℂ}
    (hp : Vanishing w (fun L i => p L i - 1))
    (hd : Vanishing w (fun L i => if t L = 1 then 0 else p L i * d L i - X)) :
    Tendsto (fun x : Sigma ι => d x.1 x.2)
      (large w ⊓ 𝓟 {x | t x.1 ≠ 1}) (𝓝 X) := by
  have h₁ : Tendsto (fun x : Sigma ι => p x.1 x.2) (large w) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using hp.prob.add_const 1
  have hr := (hd.prob.add_const X).div h₁ one_ne_zero
  rw [zero_add,div_one] at hr
  refine (hr.mono_left (show large w ⊓ 𝓟 {x | t x.1 ≠ 1} ≤ large w from inf_le_left)).congr' ?_
  apply eventually_inf_principal.mpr
  filter_upwards [h₁.eventually_ne one_ne_zero] with x hx h
  have ht : t x.1 ≠ 1 := h
  simp only [Pi.div_apply,ite_eq_right ht,sub_add_cancel,mul_div_cancel_left₀ _ hx]

variable {V' : ∀ L, Frame L (m L)} {f' : Ends.Values m} {q' : ∀ L, Coeff L (m L)}

theorem strip.probability_off (hs : c.strip)
    (hr : ∀ L, Rellich (Sector L (m L)))
    (hf : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hf' : ∀ L, Fixed false L (m L) c.t 0 0 (V' L) (f' L) (q' L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hU : uniformBulk b z (Real.cos c.t))
    (hu : c.ScaledMean m f (c.sectorLaw m V b) U)
    (hu' : c.plain.ScaledMean m f' (c.plain.sectorLaw m V' b) U)
    (hn : ∀ L i, (c.withLength m L).poly (q L i) (c.w-Complex.I*c.t) ≠ 0) :
    Tendsto (fun x : Sigma (fun L => Sector L (m L)) => c.evaluated q x.1 x.2)
      (large (c.sectorLaw m V b) ⊓ 𝓟 {x | (c.withLength m x.1).m ≠ 1})
      (𝓝 (c.terminalMean b z U)) := by
  have h : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L) :=
    fun L => (hf L).fixed c.hn
  have hp : c.plain.strip := hs
  have H := hs.splitting h hν hν' ht hz hu
  have H' := hp.splitting (V:=V') (q:=q') hf' hν hν' ht hz hu'
  have hsum := c.free_rule hr hs hU hf' H' hν hν' ht hz
  have hN := c.target_mean hs hU h H hν hν' ht hz hsum
  exact restrict_probability H.hp (c.evaluated_off hf hn hN)

#print axioms strip.splitting
#print axioms regular_first
#print axioms regular_lengths
#print axioms strip.probability_off
end XXZ.StringsIX.Resonance.Model
end
