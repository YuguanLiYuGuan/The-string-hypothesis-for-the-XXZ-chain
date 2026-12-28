import XXZ.PhaseFourSpectrum

/-! Exact counts for the direct specialization on the physical space.
There is no auxiliary fibre or parameter in these statements. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

open PhaseThreeCount hiding angle
open scoped ENNReal


open Fixed Step65.Det


namespace Spectrum

theorem rows (h : PhysicalFrame (Site.center d m) O H)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) : Rows n m (count O m d) := by
  obtain ⟨A,B,τ,g⟩ := h.homogeneous hm hd
  obtain ⟨y,hy,_⟩ := frame_count g hn hm hd
  intro r hr
  refine (sum_congr rfl (fun k hk => ?_)).trans (hy.triangular r hr)
  rw [count_eq g hn hm hd hy (mem_Icc.mp hk).2]

theorem direct (h : PhysicalFrame (Site.center d m) O H)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    finrank ℝ (directAt n (Site.center d m)) = ∑ k ∈ range (n/m+1), count O m d k ∧
    finrank ℂ (fcAlgebra n (2*cosh (angle d m))) = ∑ k ∈ range (n/m+1), count O m d k := by
  obtain ⟨A,B,τ,g⟩ := h.homogeneous hm hd
  obtain ⟨y,hy,_⟩ := frame_count g hn hm hd
  have hc : (∑ k ∈ range (n/m+1), count O m d k) = ∑ k ∈ range (n/m+1), t m d y k :=
    sum_congr rfl fun k hk => count_eq g hn hm hd hy (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [hc]
  exact joint_rank hn hm hd hy

theorem third (h : PhysicalFrame (Site.center d 3) O H)
    (hn : 0 < n) (hd : d.Coprime 3) (hk : k ≤ n/3) :
    (count O 3 d k:ℚ) = 2*n / (3*((n:ℚ)-k)) *
       ((n-k).choose (2*k):ℚ) * 3^(n-3*k) :=
  (rows h hn (by decide) hd).three hn k hk

theorem half (h : PhysicalFrame (Site.center d 2) O H)
    (hn : 0 < n) (hd : d.Coprime 2) (hk : k ≤ n/2) :
    count O 2 d k = n.choose (2*k) * 2^(n-2*k) :=
  (rows h hn le_rfl hd).two k hk

theorem formula (h : PhysicalFrame (Site.center d m) O H)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) (u : ℂ) :
    ∑ k ∈ range (n/m+1), (count O m d k:ℂ) * u^k =
      ((2*n).choose n : ℂ) + 2 * ∑ r ∈ range (n/m),
        ((2*n).choose (n-(r+1)*m) : ℂ) * (Polynomial.Chebyshev.T ℂ (r+1 : ℕ)).eval
          ((u-2)/2) := by
  simpa only [show 2 + 2*((u-2)/2) = u by ring] using (rows h hn hm hd).inversion ((u-2)/2)

theorem all_counts (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ O : Mat n, ∃ H : ℂ → FcMat n, PhysicalFrame (Site.center d m) O H ∧
      Rows n m (count O m d) ∧
      finrank ℂ (fcAlgebra n (2*cosh (angle d m))) = ∑ k ∈ range (n/m+1), count O m d k := by
  obtain ⟨O,H,h⟩ := frame_exists n (Site.center d m)
  exact ⟨O,H,h,rows h hn hm hd,(direct h hn hm hd).2⟩

end Spectrum
end XXZ.Step61.Specialize
end
