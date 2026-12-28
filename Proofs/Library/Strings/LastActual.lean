import StringsIX.LastExtend

/-! §6.1 (divisible) on physical spectra, at or away from resonance.
The only zero-free data on the contour are those used to write the
fusion sums and to count their zeros. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open Complex Set Filter Selection XXZ.Step70.Angles XXZ.Step70.Angles.Rouche
open scoped Topology
variable {M L s p : ℕ} {per : Bool} {t b d : ℝ} {K : Set ℂ}
    {V : Frame L M} {τ : Values L M} {q : Coeff L M}
set_option maxHeartbeats 1500000

theorem both_angles (hs : 1 < s) (hp : p.Coprime s)
    (ht : (s:ℝ)*t=p*Real.pi) :
    I * (t:ℂ) = Terminal.angle p s ∧ sinh (I * (t:ℂ)) ≠ 0 := by
  have h : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have ht' : t = Real.pi * (p/s : ℝ) := by
    rw [← mul_div_assoc,eq_div_iff h,mul_comm t,ht,mul_comm]
  have hu : I * (t:ℂ) = Terminal.angle p s := by rw [ht',Boundary.angle_I]
  exact ⟨hu,by rw [hu]; exact Boundary.sh_ne hs hp⟩

theorem prescribed (h : Prescribed per L M p s t b d V τ q) (i : Sector L M)
    (hs : 1 < s) (hp : p.Coprime s) (ht : (s:ℝ)*t=p*Real.pi)
    (D : Contour.Segment K 0 s) (hv : ∀ z ∈ K, z.re ≠ 0)
    (hQ : ∀ j z, D.Q j z = vertex per t (M:=M) (b,q i) z j)
    (hw : ∀ j z, D.h j z = weight per L t d b z j) :
    Approximable D := by
  obtain ⟨w,f,hf,he⟩ := sequences h hs hp (both_angles hs hp ht).1 i
  refine approximates D hs ht hv hQ ?_ hf he
  intro z hz
  rw [D.formula 0 s le_rfl (by omega) (by omega) z hz]
  simp only [scalar,F,hQ,hw]

theorem physical (h : Prescribed per L M p s t b d V τ q) (i : Sector L M)
    (hs : 1 < s) (hp : p.Coprime s) (ht : (s:ℝ)*t=p*Real.pi)
    (hk : IsCompact K) (hv : ∀ z ∈ K, z.re ≠ 0)
    (hn : safe per t s (M:=M) (b,q i) (frontier K))
    (hb : ∀ z ∈ frontier K, transfer per L t d b (τ i) 0 s z ≠ 0) :
    count (fun z => vertex per t (M:=M) (b,q i) z 0) K ≤
      count (transfer per L t d b (τ i) 0 s) K := by
  have H := h.fixed (both_angles hs hp ht).2
  let D := table (x:=(b,q i)) (M:=M) (s:=s) (per:=per) (d:=d) (L:=L) (t:=t) (f:=τ i) hk hv (H.analytic i) (H i).2 hn
  have he := prescribed h i hs hp ht D hv (by intros; rfl) (by intros; rfl)
  have hT : D.T 0 s = transfer per L t d b (τ i) 0 s := rfl
  have hQ : D.Q 0 = fun z => vertex per t (M:=M) (b,q i) z 0 := rfl
  rw [← hT,← hQ]
  exact stable D hs he (by rw [hT]; exact hb)

#print axioms prescribed
#print axioms physical
end XXZ.StringsIX.LastPair
end
