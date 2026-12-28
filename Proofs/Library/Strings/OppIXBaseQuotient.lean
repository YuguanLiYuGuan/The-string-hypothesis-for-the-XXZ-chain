import StringsIX.OppIXBaseShift
import AnnalsGibbs.NormScalarEntry
import AnnalsGibbs.TerminalNorm

/-! A shift qπi is a similarity by a diagonal sign matrix on End(V).
This similarity fixes the scalar matrices and therefore descends to
the quotient. The only correction to an entry in the coordinates of
NormScalarEntry is the ratio of two signs. The argument works at
every level, without nonvanishing assumptions on the auxiliary weights. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Product XXZ.StringsIX.Returns
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 390000

open Model Paper117B.Periodic
open Product.ScalarQuotient
variable {m n : ℕ}

def changeSign (q : ℕ) (G : EndSpace m) : EndSpace m :=
  Matrix.of fun i j => (Gauge.sign q ^ i.val * Gauge.sign q ^ j.val) * G i j

def coordSign (q : ℕ) (i : Coord m) :=
  Gauge.sign q ^ i.val.1.val * Gauge.sign q ^ i.val.2.val

theorem coordSign_norm (q : ℕ) (i : Coord m) : ‖coordSign q i‖ = 1 := by
  rw [coordSign,norm_mul,Gauge.unit,Gauge.unit,one_mul]

theorem coords_changeSign (q : ℕ) (i : Coord m) (G : EndSpace m) :
    coords m (changeSign q G) i = coordSign q i * coords m G i := by
  simp only [coords,LinearMap.coe_mk,AddHom.coe_mk,changeSign,Matrix.of_apply,coordSign,
    Fin.val_zero,pow_zero,one_mul]
  by_cases h : i.val.1 = i.val.2
  · rw [h,ite_eq_left rfl,← mul_pow,Gauge.pair,one_pow,one_mul,one_mul]
  rw [ite_eq_right h,sub_zero,sub_zero]

theorem unit_changeSign (q : ℕ) (j : Coord m) :
    changeSign q (ScalarQuotient.unit j) = coordSign q j • ScalarQuotient.unit j := by
  ext a b
  by_cases h : j.val.1 = a ∧ j.val.2 = b
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  have hz : ScalarQuotient.unit j a b = 0 := ite_eq_right h
  rw [changeSign,Matrix.of_apply,Matrix.smul_apply,hz,mul_zero,smul_zero]

theorem negative_shift (η v : ℂ) (q : ℕ) (a b : Bool) (i j : Fin (m+1)) :
    Gauge.sign q ^ i.val * -Spin.L m η (v-q*(Real.pi:ℂ)*I) (i,a) (j,b) =
      Gauge.sign q * (Gauge.sign q ^ j.val * -Spin.L m η v (i,a) (j,b)) := by
  have h := Gauge.shift η (v-q*(Real.pi:ℂ)*I) q a b i j
  rw [sub_add_cancel] at h
  change Gauge.sign q ^ i.val * -Pass.block m η _ a b i j =
    Gauge.sign q * (Gauge.sign q ^ j.val * -Pass.block m η v a b i j)
  rw [mul_neg,mul_neg,mul_neg,neg_inj,mul_comm (Gauge.sign q ^ j.val),h,
    ← mul_assoc,Gauge.pair,one_mul]

theorem site_shift (η v : ℂ) (q : ℕ) (a b : Bool) (G : EndSpace m) :
    site m η (v+q*(Real.pi:ℂ)*I) a b (changeSign q G) =
      changeSign q (site m η v a b G) := by
  ext i j
  change localAction η _ _ a b i j =
    (Gauge.sign q ^ i.val * Gauge.sign q ^ j.val) * localAction η v G a b i j
  rw [localAction_apply,localAction_apply,add_right_comm v _ η,
    show -(v+q*(Real.pi:ℂ)*I)-m*η = -v-m*η-q*(Real.pi:ℂ)*I by ring]
  simp only [Finset.mul_sum,changeSign,Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  have h : Spin.L m η (v+η+q*(Real.pi:ℂ)*I) (i,a) (k,c) * Gauge.sign q ^ k.val =
      Gauge.sign q * (Gauge.sign q ^ i.val * Spin.L m η (v+η) (i,a) (k,c)) :=
    Gauge.shift η (v+η) q a c i k
  calc
    _ = (Spin.L m η (v+η+q*(Real.pi:ℂ)*I) (i,a) (k,c) * Gauge.sign q ^ k.val) *
      G k l * (Gauge.sign q ^ l.val * -Spin.L m η (-v-m*η-q*(Real.pi:ℂ)*I) (l,c) (j,b)) := by ring
    _ = _ := by
      rw [h,negative_shift,mul_right_comm _ (G k l),mul_mul_mul_comm,Gauge.pair,one_mul]
      ring

theorem word_shift (η v : ℂ) (q : ℕ) (x y : Bits n) (G : EndSpace m) :
    word m η (v+q*(Real.pi:ℂ)*I) x y (changeSign q G) = changeSign q (word m η v x y G) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rw [word,word,LinearMap.comp_apply,LinearMap.comp_apply,site_shift,ih]

theorem entry_shift (η v : ℂ) (q : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Coord m) :
    ScalarQuotient.entry m η (v+q*(Real.pi:ℂ)*I) σ i j =
      (coordSign q i / coordSign q j) • ScalarQuotient.entry m η v σ i j := by
  have hn : coordSign q j ≠ 0 := norm_ne_zero_iff.mp (by rw [coordSign_norm]; exact one_ne_zero)
  ext x y
  have he := congrArg (fun G => coords m G i)
    (word_shift η v q (words σ x) (words σ y) (ScalarQuotient.unit j))
  rw [unit_changeSign,map_smul,map_smul,Pi.smul_apply,smul_eq_mul,coords_changeSign] at he
  simp only [ScalarQuotient.entry,Matrix.of_apply,action,scalar_shift,Matrix.smul_apply,
    map_smul,Pi.smul_apply,smul_eq_mul]
  rw [div_mul_eq_mul_div,eq_div_iff hn,mul_assoc,mul_comm _ (coordSign q j),he]
  ring

theorem entry_shift_norm (η v : ℂ) (q : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Coord m)
    (ρ : Product.State) :
    let A := ScalarQuotient.entry m η (v+q*(Real.pi:ℂ)*I) σ i j
    let Y := ScalarQuotient.entry m η v σ i j
    ‖A‖ = ‖Y‖ ∧ freeNorm ρ A = freeNorm ρ Y ∧ freeNorm ρ Aᴴ = freeNorm ρ Yᴴ := by
  dsimp only
  rw [entry_shift,Matrix.conjTranspose_smul,norm_smul,Terminal.freeNorm_smul,
    Terminal.freeNorm_smul,norm_star,norm_div,coordSign_norm,coordSign_norm,div_one,
    one_mul,one_mul,one_mul]
  exact ⟨rfl,rfl,rfl⟩

#print axioms XXZ.StringsIX.Resonance.Opp.coordSign_norm
#print axioms XXZ.StringsIX.Resonance.Opp.coords_changeSign
#print axioms XXZ.StringsIX.Resonance.Opp.unit_changeSign
#print axioms XXZ.StringsIX.Resonance.Opp.negative_shift
#print axioms XXZ.StringsIX.Resonance.Opp.site_shift
#print axioms XXZ.StringsIX.Resonance.Opp.word_shift
#print axioms XXZ.StringsIX.Resonance.Opp.entry_shift
#print axioms XXZ.StringsIX.Resonance.Opp.entry_shift_norm
end XXZ.StringsIX.Resonance.Opp
end
