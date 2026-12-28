import XXZ.PhaseFourDetFixedInterp
import XXZ.PhaseFourMinorConvert

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

/-! In the selected square block the analytic part is approximated
by a matrix of rank O(log² n). The rank may exceed the block size
for small sectors, in which case no approximation is needed. -/
variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}

def Correction (K : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  Entry A (K*K) ∧
  ∃ (r : ℕ) (W : Matrix (Fin d) (Fin r) ℂ) (Z : Matrix (Fin r) (Fin d) ℂ)
    (F : Matrix (Fin d) (Fin d) ℂ), (r:ℝ) ≤ (log K)^2 ∧
    (A-W*Z)*F=1 ∧ Entry W K ∧ Entry Z K ∧ Entry F K

theorem Correction.bounded (h : Correction K A) (hk : 2 ≤ K) :
    ∃ (r : ℕ) (W : Matrix (Fin d) (Fin r) ℂ) (Z : Matrix (Fin r) (Fin d) ℂ)
      (F : Matrix (Fin d) (Fin d) ℂ), r ≤ d ∧ (r:ℝ) ≤ (log K)^2 ∧
      (A-W*Z)*F=1 ∧ Entry W (K^3) ∧ Entry Z (K^3) ∧ Entry F K := by
  have h₁ : 1 ≤ K := by linarith
  have h₃ : K ≤ K^3 := le_self_pow₀ h₁ (by decide)
  obtain ⟨ha,r,W,Z,F,hr,hF,hW,hZ,hR⟩ := h
  by_cases hd : r ≤ d
  · exact ⟨r,W,Z,F,hd,hr,hF,hW.weaken h₃,hZ.weaken h₃,hR⟩
  have hi : Entry (1 : Matrix (Fin d) (Fin d) ℂ) 1 := by
    intro i j
    rw [Matrix.one_apply]
    split <;> simp
  refine ⟨d,A-1,1,1,le_rfl,(Nat.cast_le.mpr (le_of_not_ge hd)).trans hr,
    by simp,?_,hi.weaken (h₁.trans h₃),hi.weaken h₁⟩
  intro i j
  rw [Matrix.sub_apply]
  apply (norm_sub_le _ _).trans
  have hh : 1 ≤ K^2 := one_le_pow₀ h₁
  nlinarith only [ha i j,hi i j,hh,mul_le_mul_of_nonneg_right hk (sq_nonneg K)]

section
variable {I : Type} [Fintype I] [DecidableEq I] {α P L Q δ ε : ℝ}
  {S G F : Matrix I I ℂ} {X Y' : Matrix I (Fin d) ℂ} {Y X' : Matrix (Fin d) I ℂ}

theorem correction_of_approximation {r : ℕ} (h : Entry A (K*K)) (hc : Change X Y' Y X' α)
    (hl : F*S=1) (hp : Entry F P)
    (he : Entry (S+G-X*A*Y) δ) (hg : Series.Decomp G r 1 Q ε)
    (hc' : (Fintype.card I:ℝ) * ((Fintype.card I:ℝ)*(P*(δ+ε))) ≤ 1/2)
    (hr : (r:ℝ) ≤ (log K)^2)
    (hw : Fintype.card I * (α*1) ≤ K)
    (hz : Fintype.card I * (Q*α) ≤ K)
    (hf : Fintype.card I * ((Fintype.card I * (α*(2*P)))*α) ≤ K) :
    Correction K A := by
  obtain ⟨W,Z,R,hR,hW,hZ,hF⟩ := correct hl hp he hg hc'
  exact ⟨h,r,X'*W,Z*Y',Y*R*X,hr,hc.back hR,(hc.targetBack.prod hW).weaken hw,
    (hZ.prod hc.sourceBack).weaken hz,((hc.source.prod hF).prod hc.target).weaken hf⟩

end

theorem correction_of_phases {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (u : I → ℕ) {α P Q δ ε τ ξ : ℝ}
    {X Y' : Matrix (Step70.Volume.Index u J) (Fin d) ℂ}
    {Y X' : Matrix (Fin d) (Step70.Volume.Index u J) ℂ}
    {L : I → ℂ} {B : Matrix I J ℂ} {Y₀ : Matrix (Mark u) (J ⊕ I) ℂ}
    {G : Matrix I I ℂ} {r : ℕ}
    (h : Entry A (K*K)) (hc : Change X Y' Y X' α)
    (ht : 0 < τ) (hx : 0 ≤ ξ) (hl : ∀ i, τ ≤ ‖L i‖) (hB : Entry B ξ)
    (hy : Entry Y₀ ξ) (ht' : triBound u J τ ξ ≤ P)
    (he : Entry (blockTriangular u L B Y₀ + centreInsert u J G-X*A*Y) δ)
    (hg : Series.Decomp G r 1 Q ε) (hq : 0 ≤ Q) (hε : 0 ≤ ε)
    (hsize : Fintype.card (Step70.Volume.Index u J)=d)
    (hc' : (d:ℝ) * (d*(P*(δ+ε))) ≤ 1/2) (hr : (r:ℝ) ≤ (log K)^2)
    (hw : d * (α*1) ≤ K) (hz : d * (Q*α) ≤ K)
    (hf : d * ((d * (α*(2*P)))*α) ≤ K) : Correction K A := by
  obtain ⟨F,hF,h₁⟩ := solve u ht hx hl hB hy
  exact correction_of_approximation h hc hF (h₁.weaken ht') he
    (insert_decomp u (J:=J) hq hε hg) (by rwa [hsize]) hr (by rwa [hsize])
    (by rwa [hsize]) (by rwa [hsize])

end XXZ.Step68.Selected

end

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

def errorBound (n b : ℕ) (K : ℝ) :=
  22*n*log K + 3510*n*(log K)^3 + 4691*n*b*log K

def InverseBound {M : ℕ} (J : Matrix (Fin (M+M)) (Fin (M+M)) ℂ) (H : ℝ) : Prop :=
  Entry J H ∧ ∃ I, J*I=1 ∧ Entry I H

namespace Data
variable (r : Data w n l L K)
include r

set_option maxHeartbeats 600000 in
theorem comparison (hM : 0 < M) {J : Matrix (Fin (M+M)) (Fin (M+M)) ℂ}
    (hj : InverseBound J (K^n)) (ha : Correction K (output w n * J * w.sourceMatrix)) :
    |log ‖J.det‖ + log (columns w.sourceMatrix)+log (rows (output w n))| ≤
      10*n*log K+3510*n*(log K)^3+4680*n*b*log K := by
  let N := Fin (M+M)
  let m := Fin (2*q)
  let H := (K^n)^195
  let _ : Nonempty N := ⟨⟨0,by omega⟩⟩
  have hd : Fintype.card m + 2*b = Fintype.card N := by
    simp only [N,m,Fintype.card_fin]
    have := w.count
    omega
  have hn : (M:ℝ) ≤ n := by exact_mod_cast r.dims
  have hn' : 2 ≤ (Fintype.card N:ℝ) := by
    rw [show Fintype.card N=M+M from Fintype.card_fin _]
    exact_mod_cast (show 2 ≤ M+M by omega)
  have hN : (Fintype.card N:ℝ) ≤ K := by
    rw [show Fintype.card N=M+M from Fintype.card_fin _,Nat.cast_add]
    linarith only [hn,r.card]
  have hk := r.strip.one
  have hk' := r.size_one
  have hx : K^n ≤ H := le_self_pow₀ hk' (by decide)
  have hh := r.base_power.trans hx
  have h₀ : 0 ≤ K := zero_le_one.trans hk
  have h₃ : K^3 ≤ H := (pow_le_pow_left₀ h₀ r.base_power _).trans
    (pow_le_pow_right₀ hk' (by decide))
  have hJ : K^n ≤ H*H := hx.trans (le_mul_of_one_le_left (h₀.trans hh) (hk.trans hh))
  have hV : (K^n)^8 ≤ K*H := (pow_le_pow_right₀ hk' (show 8 ≤ 195 by decide)).trans
    (le_mul_of_one_le_left (h₀.trans hh) hk)
  have hU : (K^n)^7 ≤ K*H := (pow_le_pow_right₀ hk' (by decide : 7 ≤ 8)).trans hV
  obtain ⟨hJ₀,I,hi,hI₀⟩ := hj
  obtain ⟨hs,ht,hS,hT⟩ := r.inverses
  obtain ⟨t,W,Z,F,ht₀,ht₁,hf,hw,hz,hf'⟩ := ha.bounded r.huge
  obtain ⟨_,_,h⟩ := Step70.Volume.selected (2*b) hd J I w.sourceMatrix (output w n) w.left (back w n)
    W Z F hi hs ht hf (fun _ => 0) (by simpa [m] using ht₀) hn' (hN.trans hh) hN
    le_rfl h₃ (by positivity) (le_refl (0:ℝ)) (fun _ => le_rfl)
    (hJ₀.weaken hJ) (hI₀.weaken hJ) hS hT hw hz hf' ha.1
    (fun i j => by simpa using (r.target i j).trans hV)
    (fun i j => by simpa using (r.source i j).trans hU)
  have hk'' := log_nonneg hk
  have hT' : 0 ≤ n*log K := by positivity
  simp only [N,H,Fintype.card_fin,log_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat] at h
  linarith only [h,mul_le_mul_of_nonneg_right hn hk'',mul_le_mul_of_nonneg_right ht₁ hT']

theorem determinant (hM : 0 < M) {J : Matrix (Fin (M+M)) (Fin (M+M)) ℂ}
    (hj : InverseBound J (K^n)) (ha : Correction K (output w n * J * w.sourceMatrix)) :
    |log ‖J.det‖-mainTerm w n| ≤
      20*n*log K+3510*n*(log K)^3+4691*n*b*log K := by
  obtain ⟨hs,ht,_,_⟩ := r.inverses
  have hv : rows (output w n) ≠ 0 := by
    have he : (back w n)ᴴ * (output w n)ᴴ=1 := by rw [←conjTranspose_mul,ht,conjTranspose_one]
    simpa only [columns,conjTranspose_conjTranspose,rows] using left_positive he
  have h := r.estimate (left_positive hs) hv ‖J.det‖
  linarith only [h,r.comparison hM hj ha]

end Data

end XXZ.Step68.Selected
