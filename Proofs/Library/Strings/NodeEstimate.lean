import StringsIX.NodeSite
import StringsIX.NodeAlgebra
import StringsIX.NodeExpansion

/-! eq:Nav. The only scalar inputs are the two estimates in Proposition 3.2,
a derivative estimate for C and the weighted limit for U in eq:split. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable (c : Model)

open Prob
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {U : ℂ}

theorem rn_ne {L : ℕ} (hl : 0 < L) : c.multiplicity * (L:ℂ) ≠ 0 := by
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold multiplicity
  split <;> simp [hn]

def slopeError (m : ℕ → ℕ) (L : ℕ) :=
  ((1+(c.withLength m L).m)*logDeriv c.wall 0/2+c.lambda) / (c.multiplicity * (L:ℂ))

theorem slope_small (m : ℕ → ℕ) (w : Weights (fun L => Sector L (m L))) :
    Vanishing w (fun L _ => c.slopeError m L) := by
  obtain ⟨K,hK⟩ := c.multiplier_bound m
  have h := Vanishing.divide w (logDeriv c.wall 0/(2*c.multiplicity))
  have e := h.mul (B:=fun L _ => (c.withLength m L).m)
    (C:=K) (hK.mono fun _ hh _ => hh)
  refine ((h.add e).add (Vanishing.divide w (c.lambda / c.multiplicity))).congr ?_
  filter_upwards with L i
  simp only [slopeError,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

def scaledN (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (L : ℕ) (i : Sector L (m L)) :=
  let u := c.withLength m L
  u.element (V L) i u.op / (c.multiplicity * (L:ℂ))

private theorem scale_aux {N p d l m b e u C D j a : ℂ}
    (hN : N = p*(d-((1+m)*l/2+a)-e) + u*(1+C))
    (hl : l = b + D*j) (hD : D ≠ 0) :
    N / D = p*(d/D - (1+m)*j/2 - ((1+m)*b/2+a)/D - e/D) + (u/D)*(1+C) := by
  rw [hN,hl]
  field_simp
  ring

theorem scaled_entry (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    {L : ℕ} (hl : 0 < L) (i : Sector L (m L)) :
    let r := c.multiplicity * (L:ℂ)
    let u := c.withLength m L
    c.scaledN m V L i = u.product (f L i) *
       (c.dValue m V L i / r - (1+u.m)*c.jSite/2 -
        c.slopeError m L - u.auxC' (f L i) / r)
       + (u.auxU (f L i) / r) * (1+u.auxC (f L i)) := by
  have hr := c.rn_ne hl
  have h := (c.withLength m L).op_entry (V:=V L) (f:=f L) (a:=q L) (hf L) i
  rw [c.lambda_length] at h
  exact scale_aux h (c.site_split m L) hr

structure Splitting (m : ℕ → ℕ) (f : Ends.Values m)
    (w : Weights (fun L => Sector L (m L))) (U : ℂ) : Prop where
  hp : Vanishing w (fun L i => (c.withLength m L).product (f L i) - 1)
  hc : Vanishing w (fun L i => (c.withLength m L).auxC (f L i))
  he : Vanishing w (fun L i => (c.withLength m L).auxC' (f L i)/(c.multiplicity*(L:ℂ)))
  hu : Vanishing w (fun L i => (c.withLength m L).auxU (f L i)/(c.multiplicity*(L:ℂ)) - U)
  bp : ∃ K, ∀ᶠ L in atTop, ∀ i, ‖(c.withLength m L).product (f L i)‖ ≤ K
  bc : ∃ K, ∀ᶠ L in atTop, ∀ i, ‖(c.withLength m L).auxC (f L i)‖ ≤ K

theorem average_N {Y Z : ℂ}
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hs : c.Splitting m f (c.sectorLaw m V b) U)
    (hM : c.M1 m V b Y Z) :
    Vanishing (c.sectorLaw m V b) (fun L i => c.scaledN m V L i -
      nav (c.withLength m L).m Y Z U c.jSite) := by
  refine convergence_N (p:=fun L i => (c.withLength m L).product (f L i))
    (u:=fun L i => (c.withLength m L).auxU (f L i)/(c.multiplicity*(L:ℂ)))
    (d:=fun L i => c.dValue m V L i / (c.multiplicity*(L:ℂ)))
    (m:=fun L => (c.withLength m L).m) hs.hp hs.hc hs.he hs.hu hM
    (c.slope_small _ _) hs.bp hs.bc (c.multiplier_bound m) ?_
  filter_upwards [eventually_gt_atTop 0] with L hl i
  exact c.scaled_entry hf hl i

#print axioms slope_small
#print axioms scaled_entry
#print axioms average_N
end XXZ.StringsIX.Resonance.Model
end
