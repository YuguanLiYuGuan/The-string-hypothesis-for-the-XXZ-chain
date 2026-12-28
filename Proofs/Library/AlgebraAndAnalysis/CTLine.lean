import XXZ.Paper93BFluctSpace
import XXZ.Paper93BCTEnumerate

/-! The homogeneous centre target is determined by the remainder.
    This concerns the actual endpoint. Merely transporting degrees to a
    nearby generic target would not give this equality. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Paper93B.CT
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n m d k l : ℕ}
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}


theorem same_target (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    {w w' : Normal n m k 0} {x x' : Param n m k 0}
    (hr : Directions d w x)
    (hc : output w d (angle d m,x) = baseOffset n)
    (hc' : output w' d (angle d m,x') = baseOffset n)
    (he : Chart.monic x.1 = Chart.monic x'.1) :
    centerPolynomial x.2.1 = centerPolynomial x'.2.1 := by
  obtain ⟨U,hu,hU⟩ := correction hm hd
  have ha := (Specialize.regular hm hd hk hr hu hU).2
  obtain ⟨hr₁,hf₁,_⟩ := Chart.encoded (by omega : 0 < m) hk (Nat.zero_le k) hu w d x
  obtain ⟨hr₂,hf₂,_⟩ := Chart.encoded (by omega : 0 < m) hk (Nat.zero_le k) hu w' d x'
  rw [output_site hm hd hk (Nat.zero_le k) hu hU] at hc hc'
  have hz := unique_aux ha (hr₁.trans (he.trans hr₂.symm))
    (target_inj n (hc.trans hc'.symm))
  rw [← hf₁,← hf₂,hz]

theorem data_separate {x : Param n m k 0} {y : Param n m l 0}
    (hr : Chart.monic x.1 = Chart.monic y.1)
    (hc : (⟨k,x.2.1⟩ : Σ k, Values k 0) = ⟨l,y.2.1⟩) :
    Specialize.coeffs x = Specialize.coeffs y := by
  have hk : k=l := congrArg Sigma.fst hc
  subst l
  have he : x.2.1 = y.2.1 := eq_of_heq (Sigma.mk.inj hc).2
  have ht := congrArg (Chart.take (n-k*m)) hr
  rw [take_monic,take_monic] at ht
  unfold Specialize.coeffs
  rw [he,ht]

end XXZ.Paper93B.CT

