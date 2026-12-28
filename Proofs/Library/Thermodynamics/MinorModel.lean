import XXZ.PhaseFourMinorScatter

/-! Step 70 (8)–(10). Finite, prior to taking a subsequence. No
singular value estimate or nonvanishing of the selected determinant
appears among the inputs. -/
noncomputable section
open Matrix Real Set
namespace XXZ.Step70.Volume
variable {I J N m T : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m]

theorem Coordinates.model
    {A : Matrix N N ℂ} {U : Matrix N m ℂ} {V : Matrix m N ℂ}
    {n b : ℕ} {C B P a δ K p r : ℝ} {w : m → ℝ}
    (h : Coordinates n b C B w A U V)
    {s : Set ℂ} (hs : IsCompact s) (hd : 0 < δ) (hK : 0 ≤ K)
    (d : I → ℕ) (v : Scatter I T s δ K)
    {X Y' : Matrix (Index d J) m ℂ} {Y X' : Matrix m (Index d J) ℂ}
    (hc : Change X Y' Y X' a)
    {l : I → ℂ} {L : Matrix I J ℂ} {Z : Matrix (Mark d) (J ⊕ I) ℂ}
    (hp : 0 < p) (hr : 0 ≤ r) (hl : ∀ i, p ≤ ‖l i‖)
    (hz : Entry Z r) (hL : Entry L r)
    (ht : triBound d J p r ≤ poly P n)
    (he : Entry (blockTriangular d l L Z + centreInsert d J v.mat - X*(V*A*U)*Y)
      (1/(16*(n:ℝ)^2*poly P n)))
    (hn : 0 < (n:ℝ)) (ha : 0 ≤ P) (hC : 1 ≤ B) (h₁ : 1 ≤ log n)
    (hlog : ((v.indices.card * complexity s δ hs hd : ℕ):ℝ)*
      ((P+3) / log 2 + 1) ≤ log n)
    (hk : 16*(v.indices.card * (2 * (K/δ))) ≤ n)
    (hc₀ : Fintype.card (Index d J) = Fintype.card m)
    (hw : Fintype.card m*(a*1) ≤ poly B n)
    (hq : Fintype.card m*(K/δ*a) ≤ poly B n)
    (hcost : Fintype.card m*((Fintype.card m * (a*(2*poly P n)))*a) ≤ poly B n)
    (hsize : B*(log n)^2 ≤ (Fintype.card m:ℝ)) : Conditions n b C B w A U V := by
  obtain ⟨F,hF,hE⟩ := solve d hp hr hl hL hz
  exact h.convert hc hF (hE.weaken ht) he (v.approx hs hd hK d J) hn ha hC h₁ hlog
    hk (by positivity) hc₀ (by rwa [hc₀]) (by rwa [hc₀]) (by rwa [hc₀]) hsize

end XXZ.Step70.Volume
end
