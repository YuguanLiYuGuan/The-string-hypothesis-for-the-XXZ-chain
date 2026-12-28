import AFGOpen

/-! Translating the starting index multiplies the initial edge by rEnd
and leaves the recursion coefficients unchanged at the translated argument. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Lim Inversion.Reorder IntegerGrid
open Inversion.Reorder.Fusion (SineEnds RatEnds)
open Complex (I)
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {s c τ : ℂ → ℂ} {t b g : ℝ} {L : ℕ} {x : State L}

private theorem translate_rec {h h' a a' d d' f f' : ℕ → ℂ} {r : ℂ} {i : ℕ}
    (hh : h i = r * h' 0) (ha : ∀ n, a (i+n) = a' n)
    (hd : ∀ n, d (i+n) = d' n) (hf : ∀ n, f (i+n) = f' n)
    (n : ℕ) : fusedOp (A := ℂ) h a d f i n = r * fusedOp (A := ℂ) h' a' d' f' 0 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fusedOp]
  | one => exact hh
  | more n ih ih' =>
    simp only [fusedOp, Nat.zero_add, ha, hd, hf, ih, ih', smul_eq_mul]
    ring

theorem fusedT_open_translate (s c τ : ℂ → ℂ) (t b g : ℝ) (L i n : ℕ) (w : ℂ) :
    Inv.fusedT (.op b g) s c t L τ i (i+n) w =
      rEnd s c (t*I) b g i w *
      Inv.fusedT (.op b g) s c t L τ 0 n (2*(w/2 + i*(t*I))) := by
  unfold Inv.fusedT
  rw [Nat.add_sub_cancel_left, Nat.sub_zero]
  have hu (j : ℕ) : w/2 + ((i+j : ℕ):ℂ)*(t*I) =
      2*(w/2 + i*(t*I))/2 + j*(t*I) := by push_cast; ring
  refine translate_rec ?_ ?ha ?hd ?hf n
  case ha => exact fun j => congrArg ((Ends.op b g).a s c (t*I) L) (hu j)
  case hd => exact fun j => congrArg ((Ends.op b g).d s c (t*I) L) (hu j)
  case hf => exact fun j => congrArg τ (hu j)
  change hOpen s c (t*I) b g L i w = rEnd s c (t*I) b g i w *
    hOpen s c (t*I) b g L 0 (2*(w/2 + i*(t*I)))
  simp only [hOpen,rEnd_zero, Nat.cast_zero,zero_mul,add_zero,one_mul,
    show 2*(w/2 + i*(t*I))/2 = w/2 + i*(t*I) by ring]
  ring

/-- Action of the double-row transfer matrix with the two diagonal
boundary matrices in product form at the initial spectral parameter v. -/
def OpenAction (s c : ℂ → ℂ) (E : Set ℝ) (t b g : ℝ) (L : ℕ)
    (x : State L) (τ : ℂ → ℂ) : Prop :=
  ∀ (m : ℕ) (v : ℂ), (2*v).re ∉ E →
    op (openTransfer s c (t*I) b g m L v) x =
      Inv.fusedT (.op b g) s c t L τ 0 (m+1) (2*v) • x

theorem open_action_sinh (hx : (Inversion.Reorder.Fusion.Ends.mk t b g).Eigen L x τ) :
    OpenAction Complex.sinh Complex.cosh {0} t b g L x τ := by
  intro m v hv
  have h : v.re ≠ 0 := by simpa using hv
  let e := Inversion.Reorder.Fusion.Ends.mk t b g
  have hη : (t:ℂ)*I = e.η := mul_comm _ _
  have he := e.fused_eigen h hx 0 m (e.initial h L 0) (fun j _ => e.full_step h L 0 j)
  rw [Inversion.Reorder.Fusion.Ends.fused, Inversion.Reorder.Fusion.Ends.u_zero,
    spec_op, Nat.zero_add] at he
  rw [openTransfer,hη,hyperbolic_boundary e h]
  exact he

theorem open_action_id (hx : (RatEnds.mk b g).Eigen L x τ) :
    OpenAction id (fun _ => 1) {0} 1 b g L x τ := by
  intro m v hv
  have h : v.re ≠ 0 := by simpa using hv
  let e := RatEnds.mk b g
  have he := e.fused_eigen h hx 0 m
  rw [RatEnds.fused,RatEnds.fusedZ,RatEnds.u_zero,spec_op_id,Nat.zero_add] at he
  rw [openTransfer,Complex.ofReal_one,one_mul,rational_boundary e h,AxPass.openF_rat]
  exact he

theorem open_action_sin (hx : (SineEnds.mk t b g).Eigen L x (SineEnds.rescale L τ)) :
    OpenAction Complex.sin Complex.cos {r | Real.sin r = 0} t b g L x τ := by
  intro m v hv
  have h : Real.sin (2*(v/I).im) ≠ 0 := by
    rw [div_eq_mul_inv,Complex.inv_I,mul_neg,Complex.neg_im,Complex.mul_I_im,
      mul_neg,Real.sin_neg,neg_ne_zero]
    simpa using hv
  let e := SineEnds.mk t b g
  have he := e.fused_eigen h hx 0 m (e.initial h L 0) (fun j _ => e.full_step h L 0 j)
  have hh := open_rotate t b g m L (v/I)
  have hb := sine_boundary (SineEnds.mk t b g) (v:=v/I) h m
  simp only [SineEnds.η] at hb
  rw [div_mul_cancel₀ _ Complex.I_ne_zero,hb] at hh
  have hs := spec_op_sin t b g L (v/I) τ 0 (m+1)
  rw [Nat.zero_add,mul_assoc,div_mul_cancel₀ _ Complex.I_ne_zero] at hs
  rw [openTransfer,hh,hs]
  rw [SineEnds.fused,SineEnds.u_zero] at he
  simp only [op,map_smul,smul_apply] at he ⊢
  rw [← smul_smul]
  exact congrArg (fun y : State L => I^(2*L+1) • y) he

#print axioms fusedT_open_translate
#print axioms open_action_sinh
#print axioms open_action_id
#print axioms open_action_sin
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
