import StringsIX.PathRates
import StringsIX.PathStrip
import StringsIX.OpSegEnds

/-! Move a strict segment into its strip by translating the grid
and choosing a representative of the angle. The common multipliers
cancel from the normalized product and from both terminal errors. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs.Inversion Filter Finset
set_option maxHeartbeats 1350000

def correction (q h : ℕ → ℂ) (n : ℕ) :=
  ‖C q h 0 n / h 0‖ + ‖C q h 0 n / h n‖

theorem Translation.transfer {q h q' h' : ℕ → ℂ} {i D : ℕ}
    (e : Translation q h q' h' i D)
    (hd : 1 ≤ D) (hq : ∀ j, q j ≠ 0) :
    (∀ j ≤ D+1, q' j ≠ 0) ∧
    p q h i (i+D) = p q' h' 0 D ∧
    (i = 0 → correction q h D = correction q' h' D) := by
  obtain ⟨r,c,hr,hc,he⟩ := e.coefficients
  have hn (j : ℕ) (hj : j ≤ D+1) : q' j ≠ 0 :=
    fun hz => hq (i+j) (by rw [(he j hj).1,hz,mul_zero])
  have hf (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ D+1) :
      F q h (i+k) (i+l) = c * F q' h' k l := by
    rw [F,F,(he k (hkl.trans hl)).1,(he l hl).1,
      show Ico (i+k) (i+l) = Ico (k+i) (l+i) by rw [Nat.add_comm i k,Nat.add_comm i l],
      ← sum_Ico_add (fun j => h j / (q j * q (j+1))) k l i,Finset.mul_sum,
      Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hu := (mem_Ico.mp hj).2
    rw [(he j (by omega)).2,(he j (by omega)).1,Nat.add_assoc i j 1,
      (he (j+1) (by omega)).1,mul_mul_mul_comm r (q' k),mul_mul_mul_comm r (q' j),
      ← mul_div_assoc,mul_assoc (r*r),mul_div_mul_left _ _ (mul_ne_zero hr hr)]
    ring
  have h0 := hf 0 D (Nat.zero_le _) (Nat.le_succ D)
  have hh := (he 0 (by omega)).2
  rw [Nat.add_zero] at hh h0
  have hD := (he D (Nat.le_succ D)).2
  have h1 := hf 1 (D+1) (by omega) le_rfl
  rw [← Nat.add_assoc] at h1
  refine ⟨hn,?_,?_⟩
  · rw [p,p,A,A,B,B,h0,h1,hh,hD,mul_mul_mul_comm c _ c,mul_mul_mul_comm c _ c,
      mul_div_mul_left _ _ (mul_ne_zero hc hc)]
  intro hi
  have ht := hf 1 D hd (Nat.le_succ D)
  subst i
  rw [zero_add,zero_add] at ht
  rw [zero_add] at hD
  rw [correction,correction,C,C,ht,hh,hD,mul_div_mul_left _ _ hc,mul_div_mul_left _ _ hc]

namespace Plane.Family
variable {T : Type} {ι : ℕ → Type} [∀ L, Fintype (ι L)] (f : Family T ι)

def Regular (z : Point) : Prop :=
  ∀ t y b j, f.q t y (initial f.e.α z b) j ≠ 0

def Shifts : Prop :=
  ∀ (t : T) (y : Sigma ι) (v w : ℂ) (i M : ℕ) (n : ℤ), v.re ≠ 0 →
    f.e.u v i = w + n*(Real.pi:ℂ)*Complex.I →
      Translation (f.q t y v) (f.h y.1 v) (f.q t y w) (f.h y.1 w) i (M+2)

def InStrip (M : ℕ) (w : ℂ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ t, ∀ᶠ y in Prob.large (f.w t),
    (∀ j ≤ M+3, f.q t y w j ≠ 0) →
    ‖p (f.q t y w) (f.h y.1 w) 0 (M+2) - 1‖ ≤ Real.exp (-γ*f.scale y)

def Short (M : ℕ) (w : ℂ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ t, ∀ᶠ y in Prob.large (f.w t),
    (∀ j ≤ M+3, f.q t y w j ≠ 0) →
    correction (f.q t y w) (f.h y.1 w) (M+2) ≤ 28*Real.exp (-γ*f.scale y)

structure Strips : Prop where
  move : f.Shifts
  edge : ∀ L (v : ℂ), v.re ≠ 0 → ∀ i, f.h L v i ≠ 0
  ordinary : ∀ M w, Window f.e.α M w → f.InStrip M w
  terminal : ∀ M w, Window f.e.α M w → ∀ k : ℕ, ((M+2:ℕ):ℝ)*f.e.α = k*Real.pi → f.Short M w

variable {f} {z : Point}

theorem start_regular {a : ℝ} {b : ℕ} (hz : z.1 ≠ 0) : (initial a z b).re ≠ 0 :=
  fun h => hz (by rw [← initial_re a z b,h,mul_zero])

theorem Strips.inversion (hs : f.Strips) (hz : z.1 ≠ 0) (hq : f.Regular z) : f.InversionAt z := by
  intro b i j hij
  have hi := hij.1
  by_cases h : j = i+1
  · subst j
    refine ⟨1,one_pos,fun t => Eventually.of_forall fun y => ?_⟩
    have he := hs.edge y.1 (initial f.e.α z b) (start_regular hz)
    rw [(length_one (he i) (he (i+1)) (hq t y b i) (hq t y b _) (hq t y b _)).1,
      sub_self,norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨M,rfl⟩ : ∃ M, j = i+(M+2) := ⟨j-i-2,by omega⟩
  obtain ⟨w,n,hw,hw'⟩ := strict_window f.e hz hij
  obtain ⟨γ,hγ,hc⟩ := hs.ordinary M w hw'
  refine ⟨γ,hγ,fun t => ?_⟩
  filter_upwards [hc t] with y hy
  obtain ⟨hn,he,_⟩ := (hs.move t y _ w i M n (start_regular hz) hw).transfer
    (by omega) (hq t y b)
  rw [he]; exact hy hn

theorem Strips.cycle (hs : f.Strips) (hz : z.1 ≠ 0) (hq : f.Regular z)
    {N k : ℕ} (hN : 2 ≤ N) (hk : (N:ℝ)*f.e.α = k*Real.pi) : f.TerminalAt N z := by
  intro b hb
  obtain ⟨M,rfl⟩ : ∃ M, N = M+2 := ⟨N-2,by omega⟩
  have h' : Strict (shifted (H f.e.α z) b) 0 (0+(M+2)) := by simpa using hb
  obtain ⟨w,n,hw,hw'⟩ := strict_window f.e hz h'
  obtain ⟨γ,hγ,hc⟩ := hs.terminal M w hw' k hk
  refine ⟨γ,hγ,fun t => ?_⟩
  filter_upwards [hc t] with y hy
  obtain ⟨hn,_,he⟩ := (hs.move t y _ w 0 M n (start_regular hz) hw).transfer
    (by omega) (hq t y b)
  exact (he rfl).trans_le (hy hn)

#print axioms XXZ.StringsIX.Segment.Translation.transfer
#print axioms XXZ.StringsIX.Segment.Plane.Family.Strips.inversion
#print axioms XXZ.StringsIX.Segment.Plane.Family.Strips.cycle
end Plane.Family
end XXZ.StringsIX.Segment
end
