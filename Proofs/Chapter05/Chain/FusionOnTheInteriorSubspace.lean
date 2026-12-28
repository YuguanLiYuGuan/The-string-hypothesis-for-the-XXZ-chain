import ReadCycCore
import ReadHigh

/-! The fusion formula from the extra-site exchange relation and cyclicity.
Only the extra-site exchange theorem and the preservation of the interior
are used from the reading edition. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading.Cyc
open Complex Step61.Site.Fusion Matrix Filter
open scoped Topology

variable (c : Resonance.Model)

theorem X_exchange (hp : c.p.Coprime c.s) (e v : ℂ) : Exchanges c e v (X c e v) := by
  apply transfer
  intro t x y
  apply restrict_exchange c hp
  apply blocks
  intro f
  apply high_exchange
  unfold spectral
  ring

theorem Y_exchange (e v : ℂ) : Exchanges c e v (Y c e v) := by
  apply transfer
  intro t x y
  apply blocks
  intro f
  apply high_exchange
  unfold spectral
  rw [Nat.cast_sub c.two_le]
  push_cast
  ring

/-- Reading edition, Fusion at the extra site. This derivation follows
the cyclicity proof, including s = 2 and every spectral parameter. -/
theorem fusion (hp : c.p.Coprime c.s) (e v : ℂ) :
    J c * (R c e v c.s).submatrix c.enter c.enter =
      (sinh (v+((c.s:ℂ)-1)*c.eta 0) * sinh (v+e/2)) •
      (R c e (v+c.eta 0) (c.s-2) * J c) :=
  cyclic_intertwines c hp e v (X_exchange c hp e) (Y_exchange c e)

#print axioms X_exchange
#print axioms Y_exchange
#print axioms fusion
end XXZ.StringsIX.Highest.Ends.Reading.Cyc
end
