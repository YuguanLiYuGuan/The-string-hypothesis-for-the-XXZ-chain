import AnnalsGibbs.ClaudeTBABaxC
import Mathlib.Analysis.Meromorphic.Basic

/-! Lemma 2.2, integer starting indices. A negative starting index
uses the inverse product over the indices from i through -1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.IntegerGrid
open Lim Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

def u (η : ℂ) (i : ℤ) (w : ℂ) := w/2 + i*η

def step (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (i : ℤ) (w : ℂ) : ℂ :=
  match e with
  | .per κ _ => κ⁻¹
  | .op a b => BEnd s c η a b (u η i w) / BEnd s c η a b (-u η i w)

def factor (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (i : ℤ) (w : ℂ) : ℂ :=
  match i with
  | .ofNat n => ∏ k ∈ Finset.range n, step e s c η k w
  | .negSucc n => (∏ k ∈ Finset.range (n+1), step e s c η (.negSucc k) w)⁻¹

def edge (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (L : ℕ) (i : ℤ) (w : ℂ) :=
  factor e s c η i w * e.h s c η L 0 (2*u η i w)

variable {s c Q τ : ℂ → ℂ} {η : ℂ} {e : Ends} {L : ℕ} {z : ℂ}

theorem u_succ (η : ℂ) (i : ℤ) (w : ℂ) : u η (i+1) w = u η i w + η := by
  unfold u
  push_cast
  ring

theorem factor_zero (e : Ends) (s c : ℂ → ℂ) (η w : ℂ) : factor e s c η 0 w = 1 :=
  Finset.prod_range_zero _

theorem factor_succ (i : ℤ) {w : ℂ} (hi : step e s c η i w ≠ 0) :
    factor e s c η (i+1) w = factor e s c η i w * step e s c η i w := by
  cases i with
  | ofNat n => exact Finset.prod_range_succ _ n
  | negSucc n =>
    cases n with
    | zero =>
      rw [show Int.negSucc 0 + 1 = 0 by rfl, factor_zero]
      simp only [factor, Nat.zero_add, Finset.prod_range_one]
      exact (inv_mul_cancel₀ hi).symm
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by rfl]
      simp only [factor]
      rw [Finset.prod_range_succ _ (n+1), mul_inv, mul_assoc, inv_mul_cancel₀ hi, mul_one]

theorem factor_periodic {κ : ℂ} (hk : κ ≠ 0) (s c : ℂ → ℂ) (η : ℂ) (i : ℤ) (w : ℂ) :
    factor (.per κ hk) s c η i w = κ ^ (-i) := by
  cases i with
  | ofNat n => simp [factor, step, zpow_neg]
  | negSucc n =>
    simp [factor, step]
    exact (zpow_natCast κ (n+1)).symm.trans (by push_cast; rfl)

theorem edge_nat (e : Ends) (s c : ℂ → ℂ) (η : ℂ) (L n : ℕ) (w : ℂ) :
    edge e s c η L n w = e.h s c η L n w := by
  cases e with
  | per κ hk =>
    rw [edge, factor_periodic]
    simp [Ends.h, hPer, u, zpow_neg]
  | op a b =>
    change (∏ k ∈ Finset.range n, step (.op a b) s c η k w) *
      hOpen s c η a b L 0 (2*u η n w) = hOpen s c η a b L n w
    simp [step, hOpen, rEnd, u, mul_div_assoc]

theorem edge_per {κ : ℂ} (hk : κ ≠ 0) (s c : ℂ → ℂ) (η : ℂ) (L : ℕ) (i : ℤ) (w : ℂ) :
    edge (.per κ hk) s c η L i w = κ ^ (-i) * s (u η i w) ^ L := by
  rw [edge, factor_periodic]
  simp [Ends.h, hPer]

theorem edge_op (a b : ℝ) (s c : ℂ → ℂ) (η : ℂ) (L : ℕ) (i : ℤ) (w : ℂ) :
    edge (.op a b) s c η L i w =
      factor (.op a b) s c η i w * (s (2*u η i w) * s (u η i w) ^ (2*L)) /
        BEnd s c η a b (-u η i w) := by
  simp [edge, Ends.h, hOpen, rEnd_zero, mul_div_assoc]

theorem adjacent (i : ℤ) {w : ℂ} (hi : step e s c η i w ≠ 0)
    (hd : e.d s c η L (u η i w) ≠ 0) :
    e.d s c η L (u η i w) * edge e s c η L (i+1) w =
      e.a s c η L (u η i w) * edge e s c η L i w := by
  have hshift : edge e s c η L (i+1) w =
      factor e s c η i w * e.h s c η L 1 (2*u η i w) := by
    rw [edge, factor_succ i hi, u_succ]
    cases e with
    | per κ hk => simp [step, Ends.h, hPer, mul_assoc]
    | op a b =>
      simp [step, Ends.h, hOpen, rEnd_succ, rEnd_zero, mul_div_assoc, mul_assoc]
  have hd' : e.d s c η L (2*u η i w/2 + (↑(0:ℕ):ℂ)*η) ≠ 0 := by simpa using hd
  have hh := e.h_succ s c η L (j:=0) (w:=2*u η i w) hd'
  simp at hh
  rw [hshift,edge]
  linear_combination factor e s c η i w * hh

theorem entire_away {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ v, f v ≠ 0) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun w _ => hf.analyticAt w
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he | he
  · obtain ⟨x,hx⟩ := hne
    exact (hx (he (Set.mem_univ x))).elim
  exact he.filter_mono (nhdsNE_le_codiscrete z)

theorem away_u {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ v, f v ≠ 0)
    (i : ℤ) (η z : ℂ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, f (a * u η i w + b) ≠ 0 := by
  apply entire_away (f:=fun w => f (a * u η i w + b)) (by unfold u; fun_prop)
  obtain ⟨x,hx⟩ := hne
  refine ⟨2*((x-b)/a-i*η),?_⟩
  rwa [show a * u η i (2*((x-b)/a-i*η)) + b = x by unfold u; field_simp; ring]

theorem good (e : Ends) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c)
    (hs0 : s 0 = 0) (hc0 : c 0 ≠ 0) (hs1 : ∃ v, s v ≠ 0) (η : ℂ) (L : ℕ) (i : ℤ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, step e s c η i w ≠ 0 ∧ e.d s c η L (u η i w) ≠ 0 := by
  have h := away_u hs hs1 i η z one_ne_zero 0
  simp only [one_mul,add_zero] at h
  cases e with
  | per κ hk =>
    filter_upwards [h] with w hw
    exact ⟨inv_ne_zero hk, mul_ne_zero hk (pow_ne_zero _ hw)⟩
  | op a b =>
    have hb : ∃ v, BEnd s c η a b v ≠ 0 := ⟨0, by simp [BEnd,bEnd,hs0,hc0]⟩
    have t {d : ℂ} (hd : d ≠ 0) := away_u (BEnd_diff η a b hs hc) hb i η z hd
    filter_upwards [h, t one_ne_zero 0, t (neg_ne_zero.mpr one_ne_zero) 0,
      t (neg_ne_zero.mpr one_ne_zero) (-η), away_u hs hs1 i η z two_ne_zero 0,
      away_u hs hs1 i η z two_ne_zero η] with w hw h₁ h₂ h₃ h₄ h₅
    simp only [one_mul,neg_one_mul,add_zero,← sub_eq_add_neg] at h₁ h₂ h₃ h₄
    exact ⟨div_ne_zero h₁ h₂, div_ne_zero (mul_ne_zero (mul_ne_zero h₄ h₃)
      (pow_ne_zero _ hw)) h₅⟩

#print axioms edge_nat
#print axioms factor_periodic
#print axioms adjacent
#print axioms good
end XXZ.AnnalsGibbs.TBA.IntegerGrid
end
