import AnnalsGibbs.ClaudeTBABaxD
import StringsIX.SplitIXDerThermal

/-!
Interface with StringsIX: Lemma 2.1 and the fused eigenvalues.

The Baxter data of `Q.periodic`, `Q.openEnds` are those of `Bax.Solves` (Lemma 2.1), for all three weights and both kinds of ends.
The coefficients of (eq:TQ) of StringsIX at open ends are multiplied by 𝗌(2u+η), those of ClaudeTBA are not.  The fused
eigenvalues `Fusion.value` at the spectral argument v are the functions F_ij of 02_spectrum.tex, 300-301, at w = 2v.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge

section Baxter
variable {s c τ : ℂ → ℂ} {η z : ℂ} {L M : ℕ} {q : Fin (M+1) → ℂ}

/-- Periodic chains: a real nonzero solution of (eq:TQ) in StringsIX and an entire eigenvalue are the data of Lemma 2.1. -/
theorem solves_per (hz : z ≠ 0) (hτ : Differentiable ℂ τ) (h : (Q.periodic L M s c τ η z).RealSolution q) :
    Bax.Solves (.per z hz) s c η L τ q :=
  ⟨h.1, h.2.2, hτ, fun u _ => h.2.1 u⟩

/-- Open chains: the same.  In StringsIX the relation is multiplied by 𝗌(2u+η). -/
theorem solves_op {g g' : ℝ} (hτ : Differentiable ℂ τ) (h : (Q.openEnds L M s c τ η g g').RealSolution q) :
    Bax.Solves (.op g g') s c η L τ q := by
  refine ⟨h.1, h.2.2, hτ, fun u hu => ?_⟩
  have h1 : s (2*u + η) ≠ 0 := fun h0 => hu (by
    change s (2*u) * Lim.BEnd s c η g g' (-u - η) * s u ^ (2*L) / s (2*u + η) = 0
    rw [h0, div_zero])
  have h2 : s (2*u + η) * τ u * Bax.poly s c q (.op g g') (2*u + η) =
      s (2*u + 2*η) * Lim.BEnd s c η g g' u * s (u + η) ^ (2*L) * Bax.poly s c q (.op g g') (2*u - η) +
        s (2*u) * Lim.BEnd s c η g g' (-u - η) * s u ^ (2*L) * Bax.poly s c q (.op g g') (2*u + 3*η) := h.2.1 u
  change τ u * Bax.poly s c q (.op g g') (2*u + η) =
      s (2*u + 2*η) * Lim.BEnd s c η g g' u * s (u + η) ^ (2*L) / s (2*u + η) * Bax.poly s c q (.op g g') (2*u - η) +
        s (2*u) * Lim.BEnd s c η g g' (-u - η) * s u ^ (2*L) / s (2*u + η) * Bax.poly s c q (.op g g') (2*u + 3*η)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h1]
  linear_combination h2
end Baxter

/-! ### The fused eigenvalues -/

/-- The recursion of 02_spectrum.tex, 300-301, in both libraries. -/
theorem value_eq (h τ a d : ℕ → ℂ) (i : ℕ) :
    ∀ m, Inversion.Reorder.Fusion.value h τ a d i m = Lim.fusedOp (A := ℂ) h a d τ i m ∧
      Inversion.Reorder.Fusion.value h τ a d i (m+1) = Lim.fusedOp (A := ℂ) h a d τ i (m+1)
  | 0 => ⟨rfl, rfl⟩
  | m+1 => ⟨(value_eq h τ a d i m).2, by
      rw [Inversion.Reorder.Fusion.value_step, (value_eq h τ a d i m).1, (value_eq h τ a d i m).2]
      change _ / _ = (d (i+m))⁻¹ * (τ (i+m) * _ - a (i+m) * _)
      rw [div_eq_inv_mul]⟩

theorem value_congr {h h' τ τ' a a' d d' : ℕ → ℂ} (e1 : ∀ j, h j = h' j) (e2 : ∀ j, τ j = τ' j) (e3 : ∀ j, a j = a' j)
    (e4 : ∀ j, d j = d' j) (i m : ℕ) :
    Inversion.Reorder.Fusion.value h τ a d i m = Inversion.Reorder.Fusion.value h' τ' a' d' i m := by
  rw [funext e1, funext e2, funext e3, funext e4]

section Fused
variable (α b g : ℝ) (L : ℕ) (v : ℂ)

theorem u_eq (e : Inversion.Reorder.Fusion.Ends) (j : ℕ) : e.u v j = 2*v/2 + j*(e.α * Complex.I) := by
  change v + j*(Complex.I * e.α) = _
  ring

theorem edge_per (j : ℕ) : Inversion.Reorder.Fusion.Twisted.edge α b L v j =
    Lim.hPer Complex.sinh (α * Complex.I) (Q.twist b) L j (2*v) := by
  change (Q.twist b ^ j)⁻¹ * Complex.sinh ((Inversion.Reorder.Fusion.Twisted.grid α).u v j) ^ L = _
  rw [u_eq]; rfl

theorem twist_ne : Q.twist b ≠ 0 := Complex.exp_ne_zero _

/-- Periodic chains: the fused eigenvalues of StringsIX at v are F_{i,i+m} at w = 2v. -/
theorem spec_per (τ : ℂ → ℂ) (i m : ℕ) : Inversion.Reorder.Fusion.Twisted.spec α b L τ v i m =
    Inv.fusedT (.per (Q.twist b) (twist_ne b)) Complex.sinh Complex.cosh α L τ i (i+m) (2*v) := by
  unfold Inv.fusedT
  rw [Nat.add_sub_cancel_left, ← (value_eq _ _ _ _ i m).1]
  refine value_congr (fun j => edge_per α b L v j) (fun j => congrArg τ (u_eq v _ j)) (fun j => ?_) (fun j => ?_) i m
  · change Complex.sinh ((Inversion.Reorder.Fusion.Twisted.grid α).u v (j+1)) ^ L = Complex.sinh (_ + _) ^ L
    rw [u_eq]
    congr 2
    change _ + ((j+1 : ℕ) : ℂ) * (α * Complex.I) = _
    push_cast; ring
  · change Q.twist b * Complex.sinh ((Inversion.Reorder.Fusion.Twisted.grid α).u v j) ^ L = Q.twist b * Complex.sinh _ ^ L
    rw [u_eq]; rfl

theorem edge_op (j : ℕ) : (Inversion.Reorder.Fusion.Ends.mk α b g).edge L v j =
    Lim.hOpen Complex.sinh Complex.cosh (α * Complex.I) b g L j (2*v) := by
  have h1 : ∀ j, (Inversion.Reorder.Fusion.Ends.mk α b g).u v j = 2*v/2 + j*(α * Complex.I) := u_eq v _
  have h2 : (Inversion.Reorder.Fusion.Ends.mk α b g).B = Lim.BEnd Complex.sinh Complex.cosh (α * Complex.I) b g := by
    funext u
    change Q.ends Complex.sinh Complex.cosh (Complex.I * α) b g u = _
    rw [mul_comm Complex.I (α:ℂ)]; rfl
  unfold Inversion.Reorder.Fusion.Ends.edge Inversion.Reorder.Fusion.Ends.coeff Inversion.Reorder.Fusion.Ends.r Lim.hOpen
    Lim.rEnd
  simp only [h1, h2]
  ring

/-- Open chains: the fused eigenvalues of StringsIX at v are F_{i,i+m} at w = 2v. -/
theorem spec_op (τ : ℂ → ℂ) (i m : ℕ) : (Inversion.Reorder.Fusion.Ends.mk α b g).spec L τ v i m =
    Inv.fusedT (.op b g) Complex.sinh Complex.cosh α L τ i (i+m) (2*v) := by
  have h1 : ∀ j, (Inversion.Reorder.Fusion.Ends.mk α b g).u v j = 2*v/2 + j*(α * Complex.I) := u_eq v _
  have h2 : (Inversion.Reorder.Fusion.Ends.mk α b g).B = Lim.BEnd Complex.sinh Complex.cosh (α * Complex.I) b g := by
    funext u
    change Q.ends Complex.sinh Complex.cosh (Complex.I * α) b g u = _
    rw [mul_comm Complex.I (α:ℂ)]; rfl
  have h3 : ∀ j, (Inversion.Reorder.Fusion.Ends.mk α b g).u v (j+1) = 2*v/2 + j*(α * Complex.I) + α * Complex.I := fun j => by
    rw [h1]; push_cast; ring
  have h4 : (Inversion.Reorder.Fusion.Ends.mk α b g).η = α * Complex.I := mul_comm _ _
  unfold Inv.fusedT
  rw [Nat.add_sub_cancel_left, ← (value_eq _ _ _ _ i m).1]
  refine value_congr (fun j => edge_op α b g L v j) (fun j => congrArg τ (h1 j)) (fun j => ?_) (fun j => ?_) i m
  · unfold Inversion.Reorder.Fusion.Ends.upper
    rw [h3, h1 j, h2, h4]
    change _ = Complex.sinh (2*(2*v/2 + j*(α * Complex.I)) + 2*(α * Complex.I)) * Lim.BEnd _ _ _ b g _ *
      Complex.sinh (_ + _) ^ (2*L) / _
    rw [mul_add 2 (2*v/2 + j*(α * Complex.I))]
  · unfold Inversion.Reorder.Fusion.Ends.lower
    rw [h3, h1 j, h2, h4]
    change _ = Complex.sinh (2*(2*v/2 + j*(α * Complex.I))) *
      Lim.BEnd _ _ _ b g (-(2*v/2 + j*(α * Complex.I)) - α * Complex.I) * Complex.sinh _ ^ (2*L) / _
    rw [neg_add, ← sub_eq_add_neg]
end Fused

#print axioms solves_per
#print axioms solves_op
#print axioms spec_per
#print axioms spec_op
end XXZ.AnnalsGibbs.TBA.Bridge
end
