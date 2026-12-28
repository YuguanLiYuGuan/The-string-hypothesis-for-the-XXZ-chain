import ProofAttainPass

/-! Compactness of the same sequence of all columns and projective
coordinates. No simplicity or degree restriction on the limiting Q. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}


theorem pass_samples
    (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0)
    {S : ℕ → Sample per M hl hall}
    (hs : ∀ n, OnScale z (S n).z)
    (hZ : Tendsto (fun n => (S n).z) atTop (𝓝 z))
    (hθ : Tendsto (fun n => (S n).θ) atTop (𝓝 0))
    (ht : Tendsto (fun n => (S n).t) atTop (𝓝 t))
    (hb : Tendsto (fun n => (S n).b) atTop (𝓝 b))
    (hd : Tendsto (fun n => (S n).d) atTop (𝓝 d))
    (hr : ∀ n i, ∃ a : ℂ, a ≠ 0 ∧ ∀ j, conj (a * (S n).c i j) = a * (S n).c i j) :
    ∃ (V : Frame L M) (w : Values L M) (q : Coeff L M),
      Hom per l z t b d V w q ∧ Attain per hl hall z t b d V q := by
  choose a ha hr' using hr
  let c : ℕ → Coeff L M := fun n i => a n i • (S n).c i
  have hn (n i) : c n i ≠ 0 := smul_ne_zero (ha n i) (((S n).reg.ready i).2.1)
  obtain ⟨σ,V,q,hσ,hv,hq⟩ := RegularLimit.compact (fun n i => (S n).B i)
    c (fun n => (S n).B.orthonormal) hn
  let u (n : ℕ) (i : Sector L M) := (‖c n i‖:ℂ)⁻¹ * a n i
  have hu (n i) : u n i ≠ 0 :=
    mul_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn n i)))) (ha n i)
  have hc (n i j) : conj (u n i * (S n).c i j) = u n i * (S n).c i j := by
    unfold u
    rw [mul_assoc,map_mul,map_inv₀,conj_ofReal,hr']
  have hh (n i) : u n i • (S n).c i = normalize (c n i) := by unfold u; rw [mul_smul]; rfl
  have hne (i) : q i ≠ 0 := norm_ne_zero_iff.mp (by rw [(hq i).2]; exact one_ne_zero)
  have hvq (i) : Tendsto (fun n => u (σ n) i • (S (σ n)).c i) atTop (𝓝 (q i)) := by
    simp_rw [hh]
    exact (hq i).1
  obtain ⟨hp,w,hw⟩ := pass (S:=fun n => S (σ n)) (a:=fun n => u (σ n)) (V:=V)
    hz he (fun n => hs (σ n)) (hZ.comp hσ.tendsto_atTop) (hθ.comp hσ.tendsto_atTop) (ht.comp hσ.tendsto_atTop)
    (hb.comp hσ.tendsto_atTop) (hd.comp hσ.tendsto_atTop) hv hvq hne
    (fun n => hu (σ n)) (fun n => hc (σ n))
  exact ⟨V,w,q,hw,hp⟩

#print axioms pass_samples
end XXZ.Annals55.BetheFrame
end
