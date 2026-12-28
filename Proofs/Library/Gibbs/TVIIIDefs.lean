import AnnalsGibbs.FuseVIIProduct
import XXZ.PhaseFourSiteFusionContract

/-! Action of the two rows and the diagonal inner boundary on an
auxiliary vector. The outer boundary enters the auxiliary trace. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
open XXZ.Step61.Site.Fusion

def act (e : Ends) (v : ℂ) (i m : ℕ) {I : Type} [DecidableEq I]
    (a : List I) (f : Aux I) :=
  pass m e.η (fun _ => e.u v i) a
    (Spin.diagAux (e.inner v i m)
      (pass m e.η (fun _ => e.u v i) a.reverse f))

def marked (e : Ends) (v : ℂ) (i m : ℕ) {I : Type} [DecidableEq I]
    (a : List I) (w : (I → Bool) → ℂ) : (I → Bool) → ℂ :=
  fun x => ∑ k ∈ Finset.range (m+1), e.outer v i m k * e.act v i m a (Spin.slot k w) k x

end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Ends
end
