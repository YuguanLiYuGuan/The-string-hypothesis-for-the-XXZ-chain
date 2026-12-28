import XXZ.PhaseFourHardyPair

/-! Reflection and the cyclic action. The symmetry involves the reversed
order of the factors, which is essential on a complex parameter circle. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y


theorem gen_adjoint {B V : C(T,Op)} {a : T}
    (h : ∀ t, B (t+a) * V t = star (V (-(t+a))) * B t) :
    form B * generator a V = star (generator a V) * form B := by
  have eq : star (rot (E:=E) (-a)) = rot a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,inner_rot]
  rw [generator,star_mul,eq,times_adjoint (B:=⟨fun t => star (V t),by fun_prop⟩) (fun _ => rfl)]
  apply ContinuousLinearMap.ext
  intro x
  change form B (generator a V x) = times _ (rot a (form B x))
  apply Lp.ext
  filter_upwards [form_ae B (generator a V x),
      (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae (gen_ae a V x),
      applied (⟨fun t => star (V t),by fun_prop⟩ : C(T,Op)) (rot a (form B x)),
      rot_ae a (form B x),(measurePreserving_add_right μ a).quasiMeasurePreserving.ae (form_ae B x)]
    with t h₁ h₂ h₃ h₄ h₅
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  rw [h₂,h₄,h₅]
  rw [show -(t+a) = -t-a by abel]
  simpa only [sub_add_cancel,neg_neg,mul_apply_eq_comp] using!
    DFunLike.congr_fun (h (-t-a)) (x (-t-a))

omit [CompleteSpace E] in
theorem gen_commute {V A : C(T,Op)} {a : T}
    (h : ∀ t, A (t+a) * V t = V t * A t) (x : Loop E) :
    times A (generator a V x) = generator a V (times A x) := by
  apply (show Function.Injective (rot (E:=E) a) from
    Function.LeftInverse.injective (g:=rot (-a)) (fun x => by simpa using rot_neg (-a) x))
  apply Lp.ext
  filter_upwards [rot_ae a (times A (generator a V x)),
      (measurePreserving_add_right μ a).quasiMeasurePreserving.ae (applied A (generator a V x)),
      gen_step a V x,rot_ae a (generator a V (times A x)),gen_step a V (times A x),
      applied A x] with t h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  exact DFunLike.congr_fun (h t) _

omit [CompleteSpace E] in
theorem gen_shift (V : C(T,Op)) (a : T) (k : ℤ) (x : Loop E) :
    generator a V (shift k x) = fourier k (-a) • shift k (generator a V x) := by
  change rot (-a) (times V (shift k x)) = _
  rw [shift_mul,shift_rot]
  rfl

theorem plusminus {d : ℕ} {a : T} (ha : IsPrimitiveRoot (fourier 1 a) d) :
    fourier (d:ℤ) (-a) = 1 ∧ fourier (-(d:ℤ)) (-a) = 1 := by
  rw [fourier_neg_arg,fourier_neg,← pow_fourier,ha.pow_eq_one,map_one,fourier_neg_arg,neg_neg,
    ←pow_fourier,ha.pow_eq_one]
  exact ⟨rfl,rfl⟩

end XXZ.Step65.Hardy
end
