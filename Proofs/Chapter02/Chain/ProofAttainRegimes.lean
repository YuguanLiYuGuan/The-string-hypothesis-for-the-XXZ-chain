import ProofAttainRational

/-! 02_spectrum.tex 197–243. Actual physical regimes. The limits use one
sequence across all columns, with an independent scalar for each Q. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

open AnnalsGibbs.Inversion.Reorder.Fusion
open scoped Real
theorem Attain.sequence (h : Attain per hl hall z t b d V q) :
    ∃ (S : ℕ → Sample per M hl hall) (a : ℕ → Sector L M → ℂ),
      (∀ n, OnScale z (S n).z) ∧ (∀ n i, a n i ≠ 0) ∧
      Tendsto (fun n => ((S n).z,(S n).θ,(S n).t,(S n).b,(S n).d,
        (fun i => (S n).B i),fun i => a n i • (S n).c i))
        atTop (𝓝 (z,(0 : Fin L → ℂ),t,b,d,(fun i => V i),q)) := by
  obtain ⟨f,hf,hlim⟩ := mem_closure_iff_seq_limit.mp h
  have hh (n) : ∃ (s : Sample per M hl hall) (a : Sector L M → ℂ),
      OnScale z s.z ∧ (∀ i, a i ≠ 0) ∧ f n = (s.z,s.θ,s.t,s.b,s.d,(fun i => s.B i),fun i => a i • s.c i) := by
    obtain ⟨Z,θ,T,B,D,U,w,c,a,hr,hs,ha,he⟩ := hf n
    exact ⟨⟨Z,θ,T,B,D,U,w,c,hr⟩,a,hs,ha,he⟩
  choose S a hs hne he using hh
  exact ⟨S,a,hs,hne,(funext he : f = _) ▸ hlim⟩

theorem plane_nonzero (hl : 0 < t) (hr : t < π) : sinh (I*t) ≠ 0 := by
  rw [mul_comm,sinh_mul_I,← ofReal_sin]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hl hr).ne') I_ne_zero

theorem plane (per : Bool) (hM : M ≤ L) (ht : 0 < t) (ht' : t < π) (b d : ℝ) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M),
      Selection.Fixed per L M t b d V w q ∧ Achieved per t b d V q :=
  at_one per hM (plane_nonzero ht ht') b d

theorem reduced (per : Bool) {p s : ℕ} (hL : 0 < L) (hM : M ≤ L)
    (hs : 1 < s) (hp : p.Coprime s) (ht : (s:ℝ) * t = p * π)
    (h1 : 0 < t) (h2 : t < π) (b d : ℝ) :
    ∃ S : Selection.Selected per L M p s t b d, Achieved per t b d S.B S.q :=
  rational_regular per hL hM hs hp ht (plane_nonzero h1 h2) b d

theorem axis (per : Bool) (hM : M ≤ L) (ht : 0 < t) (b d : ℝ) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M),
      Hom per (order per L) I t b d V w q ∧ PaperAttain per I t b d V q := by
  refine paper per hM (Or.inr conj_I) ?_ b d
  rw [Limit.s_I,mul_comm,Complex.sin_mul_I,← ofReal_sinh]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne') I_ne_zero

theorem isotropic (per : Bool) (hM : M ≤ L) (b d : ℝ) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M),
      Hom per (order per L) 0 1 b d V w q ∧ PaperAttain per 0 1 b d V q :=
  paper per hM (Or.inl (map_zero _)) (by simp [Limit.s_zero,I_ne_zero]) b d

#print axioms Attain.sequence
#print axioms plane
#print axioms reduced
#print axioms axis
#print axioms isotropic
end XXZ.Annals55.BetheFrame
end
