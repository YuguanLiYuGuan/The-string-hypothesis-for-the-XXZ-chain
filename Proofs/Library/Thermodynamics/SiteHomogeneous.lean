import XXZ.PhaseFourSiteMatrix
import XXZ.PhaseFourSiteTransfer

/-! Step 61 resolve §4 at the homogeneous source. Every column of the
analytic saturated frame has a monic Baxter polynomial, a scaled companion
and the prescribed centre equation. This does not assert distinctness of
the centre pairs on different columns. -/
noncomputable section
open Polynomial Matrix Complex Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}

structure Homogeneous (n m d : ℕ) (U : Mat n) (H : ℂ → Sq n ℂ)
    (A B : Word n → ℂ → ℂ[X]) (τ : Word n → ℂ → ℂ → ℂ) : Prop where
  frame : PhysicalFrame (center d m) U H
  eigen : ∀ᶠ z in 𝓝 (angle d m), ∀ i u, Step60.Fusion.T n z u *ᵥ column H i z =
    τ i z u • column H i z
  solution : ∀ i, RegularPair n m d (A i) (B i)
  branch : ∀ i, FirstOrder.Branch n (angle d m) (A i) (τ i)
  first : ∀ j : Fin n, Recovered H (angle d m) (fun p => p.w (.inl j))
    (fun i z => (A i z).coeff j.val)
  second : ∀ j : Fin n, Recovered H (angle d m) (fun p => δ m p.η * p.w (.inr j))
    (fun i z => (B i z).coeff j.val)

theorem PhysicalFrame.homogeneous (h : PhysicalFrame (center d m) U H)
    (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ (A B : Word n → ℂ → ℂ[X]) (τ : Word n → ℂ → ℂ → ℂ),
      Homogeneous n m d U H A B τ := by
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  choose w hw using fun i => (h.line i).coefficients
  choose A B hr he using fun i => (hw i).regular hm hd (h.line i)
  choose k hk using fun i => Function.ne_iff.mp (h.line i).ne
  refine ⟨A,B,fun i => value (k i) (column H i),h,
    eventually_all.mpr (fun i => (h.line i).eigen (hk i) hs),hr,?_,?_,?_⟩
  · exact fun i => (hw i).branch (h.line i) (hk i) hs (hr i).first (hr i).monic
      ((he i).mono fun _ e => e.1)
  · exact fun j => recover_matrix h (fun i => (hr i).first.coeff j.val)
      (fun i => (scaled_related (hw i) (he i) j).1)
  exact fun j => recover_matrix h (fun i => (hr i).second.coeff j.val)
    (fun i => (scaled_related (hw i) (he i) j).2)

theorem homogeneous_all (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ (U : Mat n) (H : ℂ → Sq n ℂ) (A B : Word n → ℂ → ℂ[X])
      (τ : Word n → ℂ → ℂ → ℂ), Homogeneous n m d U H A B τ := by
  obtain ⟨U,H,h⟩ := frame_exists n (center d m)
  exact ⟨U,H,h.homogeneous hm hd⟩

variable {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem Homogeneous.same_pair (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    {i j : Word n} (he : FirstOrder.EqualJet (angle d m) (τ i) (τ j)) :
    A i (angle d m) = A j (angle d m) ∧ B i (angle d m) = B j (angle d m) :=
  FirstOrder.separates hn hm hd (h.branch i) (h.branch j)
    (h.solution i).center (h.solution j).center he

end XXZ.Step61.Site
