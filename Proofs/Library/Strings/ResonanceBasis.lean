import StringsIX.ResonanceMatrix
import StringsIX.ResonanceLine

/-! Matrix statement of Lemma 5.4 for a differentiable family of joint
eigenlines. The equalities on the input basis are the undifferentiated
fusion actions. The value of the normalized operator at zero and the
actions of its first coefficient and of the spectral derivatives follow. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open Filter Matrix
open scoped Topology
variable {ι τ : Type} [Fintype ι] [DecidableEq ι]

theorem scalar_on_span {x : τ → ι → ℂ}
    (hx : Submodule.span ℂ (Set.range x) = ⊤)
    {T : Matrix ι ι ℂ} {m : ℂ} (he : ∀ i, T *ᵥ x i = m • x i) :
    T = m • 1 := by
  have h : T.mulVecLin = (m • (1:Matrix ι ι ℂ)).mulVecLin := by
    apply LinearMap.ext_on hx
    rintro _ ⟨i,rfl⟩
    rw [mulVecLin_apply,mulVecLin_apply,smul_mulVec,one_mulVec,he]
  apply Matrix.mulVec_injective
  exact congrArg DFunLike.coe h

def derivM (A : ℂ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => deriv (fun z => A z i j) 0

theorem spectral {A : ℂ → Matrix ι ι ℂ} {x : ι → ℂ} {f : Germ}
    (ha : ∀ i j, DifferentiableAt ℂ (fun z => A z i j) 0)
    (hf : DifferentiableAt ℂ f 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), A z *ᵥ x = f (0,z) • x) :
    derivM A *ᵥ x = slope f • x := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:ℂ),z))
    (0:ℂ) ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id' (0:ℂ)))
  ext i
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun j _ => (ha i j).hasDerivAt.mul_const (x j))
  have h' := (hd.mul_const (x i)).congr_of_eventuallyEq
    (f₁ := fun z => (A z *ᵥ x) i) (he.mono fun z he => congrFun he i)
  exact h.unique h'

variable {s : ℕ} {ω : ℂ}

theorem diagonal {d : τ → Line s ω} {x : τ → ℂ → ι → ℂ}
    {A C M : ℂ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ} {h hs m J ν : ℂ}
    (hx : Submodule.span ℂ (Set.range fun i => x i 0) = ⊤)
    (dx : ∀ i j, DifferentiableAt ℂ (fun z => x i z j) 0)
    (da : ∀ i j, DifferentiableAt ℂ (fun z => A z i j) 0)
    (dc : ∀ i j, DifferentiableAt ℂ (fun z => C z i j) 0)
    (dm : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) 0)
    (ea : ∀ i, ∀ᶠ z in 𝓝 (0:ℂ), A z *ᵥ x i 0 = (d i).f 0 s (0,z) • x i 0)
    (eb : ∀ i, B *ᵥ x i 0 = (d i).f 1 (s+1) 0 • x i 0)
    (ec : ∀ i, ∀ᶠ z in 𝓝 (0:ℂ), C z *ᵥ x i 0 = (d i).f 1 s (0,z) • x i 0)
    (em : ∀ i, ∀ᶠ z in 𝓝 (0:ℂ), M z *ᵥ x i z = (d i).M z • x i z)
    (edges : ∀ i, (d i).H 0 = h ∧ (d i).h 0 s = hs ∧ (d i).U 0 = m ∧
      logSlope (d i).H = J ∧ deriv (d i).U 0 = ν) :
    let Y := N (A 0) B (C 0) (derivM A) (derivM C) (derivM M) h hs ω J ν m
    M 0 = (1+m) • 1 ∧
    (∀ i, Y *ᵥ x i 0 =
      ((1-m)*((d i).f 0 s 0 * (d i).f 1 (s+1) 0 / (h*hs))*logSlope (d i).Q) • x i 0) ∧
    (m=1 → Y=0) := by
  have ini : M 0 = (1+m) • 1 := by
    apply scalar_on_span hx
    intro i
    rw [← (edges i).2.2.1,← (d i).M0]
    exact (em i).self_of_nhds
  refine ⟨ini,?_⟩
  suffices H : ∀ i, N (A 0) B (C 0) (derivM A) (derivM C) (derivM M) h hs ω J ν m *ᵥ x i 0 =
      ((1-m)*((d i).f 0 s 0 * (d i).f 1 (s+1) 0 / (h*hs))*logSlope (d i).Q) • x i 0 from
    ⟨H,fun hr => resonance (p:=fun i => (d i).f 0 s 0 * (d i).f 1 (s+1) 0 / (h*hs))
      (P:=fun i => logSlope (d i).Q) hx m hr H⟩
  intro i
  obtain ⟨h0,_,hm,hJ,hν⟩ := edges i
  have hμ := eigen_deriv (U:=derivM M)
    (x:=fun j => deriv (fun z => x i z j) 0)
    (fun u v => (dm u v).hasDerivAt) (fun j => (dx i j).hasDerivAt) (d i).dM.hasDerivAt
    (by rw [ini,(d i).M0,hm]) (em i)
  exact eval (ea i).self_of_nhds (eb i) (ec i).self_of_nhds
    (spectral da ((d i).df 0 s (by omega) (by omega)) (ea i))
    (spectral dc ((d i).df 1 s (by omega) (by omega)) (ec i)) hμ
    (by rw [← h0,← hm,← hJ,← hν]; exact (d i).expression)

#print axioms scalar_on_span
#print axioms spectral
#print axioms diagonal
end XXZ.StringsIX.Resonance
end
