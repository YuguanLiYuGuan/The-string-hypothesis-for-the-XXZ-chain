import XXZ.PhaseFourGAnglePotentialPacking
import XXZ.PhaseFourSiteStripExponential

/-! Step 70, step70_assignment.md §§4–5. Match the selected
components to real phase levels. A level cannot correspond to two
different components, because the zero near that level is unique.
Every required member has a polynomial root in the same component. -/
noncomputable section
open Set Metric Filter MeasureTheory Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Assignment.Discs Harmonic Fusion
open Contour Contour.Extension Rouche Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α l M b r c C σ δ ρ D R p A : ℝ} {n j : ℕ}
  {ι : Type*} {F : Family p ι} {S : Finset (Set ℂ)}
  {t : Contour.Extension α} {f : ℂ → ℂ}

theorem numbered_pieces (h : Phase.Band f σ n (l-2*δ) (M+2*δ) ρ c C)
    (hv : F.Valid) (hs : F.short r) (hr : 2*r ≤ δ) (hh : 2*r ≤ min b (c*b/C))
    (hb : 0 < b) (hb' : b ≤ δ) (hr' : b < ρ)
    (hS : S ⊆ F.chosen l M r)
    (hz : ∀ K ∈ S, ∀ z ∈ frontier K, 1+f z ≠ 0)
    (hp : ∀ K ∈ S, 0 < phaseCount f K) :
    ∃ x : Set ℂ → ℝ, InjOn x (↑S : Set (Set ℂ)) ∧
      ∀ K ∈ S, x K ∈ Icc (l-2*δ) (M+2*δ) ∧
        Booking.Numbered (realPhase σ n (l-2*δ) f) n (x K) ∧
        ∃ z ∈ K, dist z (x K:ℂ) ≤ fusionError n := by
  have h₁ (K) (hK : K ∈ S) : ∃ x ∈ Icc (l-2*δ) (M+2*δ),
      Booking.Numbered (realPhase σ n (l-2*δ) f) n x ∧
      ∃ z ∈ K, 1+f z = 0 ∧ dist z (x:ℂ) ≤ fusionError n := by
    obtain ⟨E,x,hE,he,_,hx⟩ := h.numbering (hv.compact (Family.chosen_subset (hS hK))) hb hr'
      (member_location hs (hS hK) hr hh hb') (hz K hK)
    have ht : E.card = phaseCount f K := hE
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (ht.symm ▸ hp K hK : 0 < E.card)
    exact ⟨x z,(hx z hz).1,(hx z hz).2.1,z,((he z).mp hz).1,
      ((he z).mp hz).2,(hx z hz).2.2⟩
  choose! x hx using h₁
  refine ⟨x,?_,?_⟩
  · intro K hK L hL he
    obtain ⟨ha,hb,z,hz,he₁,hd⟩ := hx K hK
    obtain ⟨_,_,w,hw,he₂,hd'⟩ := hx L hL
    obtain ⟨_,_,_,_,hu⟩ := h.zero_near_center ha hb
    rw [←he] at hd'
    have heq := (hu z (hd.trans h.error) he₁).trans (hu w (hd'.trans h.error) he₂).symm
    by_contra hn
    exact Set.disjoint_left.mp (Discs.disjoint (Family.chosen_subset (hS hK))
      (Family.chosen_subset (hS hL)) hn) hz (heq.symm ▸ hw)
  intro K hK
  obtain ⟨ha,hb,z,hz,_,hd⟩ := hx K hK
  exact ⟨ha,hb,z,hz,hd⟩

variable {β : ℕ → ℝ} (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

theorem localError_of_small (h : Fusion.Band.Small d w α) : LocalError d w α := by
  intro z i m hz he
  exact h z i m hz (by push_cast;rw [←add_assoc];exact he)

def GoodCentre (t : Contour.Extension α) (n : ℕ) (l M x : ℝ) : Prop :=
  x ∈ Icc l M ∧ Booking.Numbered (realPhase t.σ n l (sampleFactors d w t n).psi) n x ∧
  ∀ k : ℕ, 0 < k → k ≤ t.u → ∃ z : ℂ,
    (polynomials d w n).eval (Phase.X z) = 0 ∧
    dist z ((x:ℂ) + memberAngle t (β n) k*Complex.I) ≤ assignmentError n

theorem ActualCover.centres
    (hx : ActualCover d w α j t n l M δ r D R)
    (h : Phase.Band (sampleFactors d w t n).psi t.σ n (l-2*δ) (M+2*δ) ρ c C)
    (hr : 2*r ≤ δ) (hh : 2*r ≤ min b (c*b/C))
    (hb : 0 < b) (hb' : b ≤ δ) (hr' : b < ρ)
    (hsmall : n*C*fusionError n ≤ 1/4)
    (hsize : (2*Family.smallCoeff D)*n*minRadius n+fusionError n ≤ assignmentError n) :
    let ν := empirical n (lifts (polynomials d w n))
    ∃ (I : Finset ℝ) (L H : ℝ),
      (∀ x ∈ I, GoodCentre d w t n (l-2*δ) (M+2*δ) x) ∧
      RectangleBounds ν l M (leftLine α j) r L ∧
      RectangleBounds ν l M (rightLine α j) r H ∧
      |(I.card:ℝ)/n - (L-H)| ≤
        ComponentTable.coverError (Family.bigCoeff D) (Family.smallCoeff D) (2*C) n R := by
  obtain ⟨B,E,hB,hs,hL,hH,hK⟩ := hx
  let P := polynomials d w n
  let F := discs (lifts P) t (β n) n B E
  let V := F.chosen l M r
  let e := t.u+t.v
  let u := fun K => (Rouche.count (vertices t n P (β n) e) K).toNat
  let v := fun K => (Rouche.count (vertices t n P (β n) (e+1)) K).toNat
  let f := (sampleFactors d w t n).psi
  let S := V.filter (fun K => ¬ F.Exceptional K ∧ v K < u K)
  have hS : S ⊆ V := Finset.filter_subset _ _
  have hcount (K) (hi : K ∈ V) : v K ≤ u K ∧ u K ≤ v K + phaseCount f K ∧
      (¬ F.Exceptional K → phaseCount f K ≤ 1) := by
    have hq := (hK K hi).2
    exact ⟨hq.1,hq.2.1,fun he => (hq.2.2 (hB.ordinary (Family.chosen_subset hi) he)).1⟩
  have hdiff := selected_estimate h hB.valid hs hB.sizes rfl hr hh hb hb' hr' hsmall
    u v (fun K h => (hK K h).1) hcount
  have hp (K) (hi : K ∈ S) : 0 < phaseCount f K := by
    have h₁ := (Finset.mem_filter.mp hi).2.2
    have h₂ := (hcount K (hS hi)).2.1
    omega
  obtain ⟨x,hin,hx⟩ := numbered_pieces h hB.valid hs hr hh hb hb' hr' hS
    (fun K hi => (hK K (hS hi)).1) hp
  refine ⟨S.image x,_,_,?_,hL,hH,?_⟩
  · intro y hy
    obtain ⟨K,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h1,h2,z,hz,hd⟩ := hx K hi
    refine ⟨h1,h2,?_⟩
    obtain ⟨hi',he,hp⟩ := Finset.mem_filter.mp hi
    have hD := hB.ordinary (Family.chosen_subset hi') he
    obtain ⟨_,_,_,hg⟩ := (((hK K hi').2).2.2 hD).2 hp
    intro k hk hk'
    obtain ⟨y,hy,he,_⟩ := hg k hk hk'
    refine ⟨_,he,?_⟩
    rw [dist_add_right]
    exact (dist_triangle _ z _).trans ((add_le_add (hD y hy z hz) hd).trans hsize)
  rw [Finset.card_image_of_injOn hin]
  simpa only [componentTotal,Nat.cast_sum] using hdiff

end XXZ.Step70.Angles.Potential
end
