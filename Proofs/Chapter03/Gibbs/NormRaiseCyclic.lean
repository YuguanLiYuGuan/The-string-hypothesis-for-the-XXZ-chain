import AnnalsGibbs.NormRaise

/-! Two spectral points suffice. First separate the two terms in the
raising formula at j=0. On every subsequent row one of them is already
known, including the case of an index outside the auxiliary space.
Only the quantum integers up to M are used.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product
open Complex Finset Matrix
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 900000
variable {M i j : ℕ} {η v w d : ℂ}

variable {D : Module.End ℂ (Pairs M M)}

def RaisesBA (η w v : ℂ) (D : Module.End ℂ (Pairs M M)) : Prop :=
  ∀ G, D G = 0 → D (raisingBA η w v G) = 0

theorem RaisesBA.equation (h : RaisesBA η w v D) (hi : i ≤ M) (hj : j ≤ M)
    (he : D (Exchange.basis M j i) = 0) :
    (p η (j+1) * S η w (M-i)) • D (Exchange.basis M (j+1) i) +
      (p η (i+1) * S η v j) • D (Exchange.basis M j (i+1)) = 0 := by
  rw [←map_smul,←map_smul,←map_add,←raisingBA_basis η w v hi hj]
  exact h _ he

theorem RaisesBA.axis (h : RaisesBA η w v D) (h' : RaisesBA η (w+d) (v+d) D)
    (h0 : D (Exchange.basis M 0 0) = 0) (hd : sinh d ≠ 0)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M → p η k ≠ 0)
    (hs : ∀ k : ℕ, 0 < k → k ≤ M → sinh (k*η - (v-w)) ≠ 0)
    (hi : i ≤ M) : D (Exchange.basis M 0 i) = 0 := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    have he := ih (by omega)
    have ha := h.equation (by omega) (by omega) he
    have hb := h'.equation (by omega) (by omega) he
    have det : S η w (M-i)*S η (v+d) 0 - S η (w+d) (M-i)*S η v 0 =
        sinh (((M-i:ℕ):ℂ)*η - (v-w)) * sinh d := by
      have hr := difference (w+((M-i:ℕ):ℂ)*η) v d
      rw [show w+((M-i:ℕ):ℂ)*η-v=((M-i:ℕ):ℂ)*η-(v-w) by ring,
        show w+((M-i:ℕ):ℂ)*η+d=w+d+((M-i:ℕ):ℂ)*η by ring] at hr
      simpa [S] using hr
    have hn : p η (i+1) * (sinh (((M-i:ℕ):ℂ)*η-(v-w))*sinh d) ≠ 0 :=
      mul_ne_zero (hp _ (by omega) (by omega)) (mul_ne_zero (hs _ (by omega) (by omega)) hd)
    funext q
    have ha' := congrFun ha q
    have hb' := congrFun hb q
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ha' hb' ⊢
    apply mul_left_cancel₀ hn
    rw [←det]
    linear_combination S η w (M-i) * hb' - S η (w+d) (M-i) * ha'

theorem RaisesBA.all (h : RaisesBA η w v D)
    (haxis : ∀ k : ℕ, k ≤ M → D (Exchange.basis M 0 k) = 0)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M → p η k ≠ 0) (ht : η.re = 0) (hw : w.re ≠ 0)
    (hj : j ≤ M) (i : ℕ) : D (Exchange.basis M j i) = 0 := by
  induction j generalizing i with
  | zero =>
    by_cases he : i ≤ M
    · exact haxis i he
    have hz : Exchange.basis M 0 i = 0 := by
      funext q
      simp [Exchange.basis,show q.2.val ≠ i by omega]
    rw [hz,map_zero]
  | succ j ih =>
    by_cases he : i ≤ M
    · have hd := h.equation he (by omega : j ≤ M) (ih (by omega) i)
      rw [ih (by omega) (i+1),smul_zero,add_zero] at hd
      exact (smul_eq_zero.mp hd).resolve_left
        (mul_ne_zero (hp _ (by omega) (by omega)) (sinh_off (by simp [ht,hw])))
    have hz : Exchange.basis M (j+1) i = 0 := by
      funext q
      simp [Exchange.basis,show q.2.val ≠ i by omega]
    rw [hz,map_zero]

theorem RaisesBA.zero (h : RaisesBA η w v D) (h' : RaisesBA η (w+d) (v+d) D)
    (h0 : D (Exchange.basis M 0 0) = 0) (hd : sinh d ≠ 0)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M → p η k ≠ 0)
    (hs : ∀ k : ℕ, 0 < k → k ≤ M → sinh (k*η - (v-w)) ≠ 0)
    (ht : η.re = 0) (hw : w.re ≠ 0) : D = 0 := by
  have haxis := fun k => h.axis (i:=k) h' h0 hd hp hs
  apply LinearMap.pi_ext
  intro i z
  have he : Pi.single i z = z • Exchange.basis M i.1.val i.2.val := by
    funext q
    simp [Pi.single_apply,Exchange.basis,Prod.ext_iff,Fin.ext_iff]
  rw [he,map_smul,h.all haxis hp ht hw (by omega),smul_zero]
  rfl

#print axioms RaisesBA.equation
#print axioms RaisesBA.axis
#print axioms RaisesBA.all
#print axioms RaisesBA.zero
end XXZ.AnnalsGibbs.Product
end
