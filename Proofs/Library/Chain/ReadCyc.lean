import ReadCycStep

/-! Cyclicity, and uniqueness of an intertwiner with a prescribed
highest-weight column. Only the down-to-up entry is needed. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading.Cyc
open Complex Step61.Site.Fusion Matrix Filter
open scoped Topology

variable (c : Resonance.Model)

def highest : State c → ℂ := ket c 0 c.topHeight

def Stable (e v : ℂ) (U : Submodule ℂ (State c → ℂ)) :=
  ∀ t : ℂ, ∀ w ∈ U, left c e v t false true *ᵥ w ∈ U

theorem generated (hp : c.p.Coprime c.s) {e v : ℂ} (hv : Regular c e v)
    (U : Submodule ℂ (State c → ℂ)) (hU : Stable c e v U)
    (h0 : highest c ∈ U) (n : ℕ) (j : c.Core) (i : Fin c.s) (hn : j.val+i.val ≤ n) :
    ket c j i ∈ U := by
  induction n generalizing j i with
  | zero =>
    rw [show j = 0 by apply Fin.ext; change j.val = 0; omega,
      show i = c.topHeight by apply Fin.ext; change i.val = 0; omega]
    exact h0
  | succ n ih =>
    by_cases hj : j.val = 0
    · by_cases hi : i.val = 0
      · exact ih j i (by omega)
      let k : Fin c.s := ⟨i.val-1, by omega⟩
      have hk : i.val=k.val+1 := by simp [k]; omega
      have hne : Spin.p (c.eta 0) (k.val+1) ≠ 0 :=
        c.midWeight_ne hp ⟨k.val, by omega⟩
      apply (U.smul_mem_iff (mul_ne_zero hne (neg_ne_zero.mpr (hv j k)))).mp
      rw [← separate_right c e v j hk]
      exact hU _ _ (ih j k (by omega))
    let k : c.Core := ⟨j.val-1, by omega⟩
    have hk : j.val=k.val+1 := by simp [k]; omega
    apply (U.smul_mem_iff (mul_ne_zero (c.midWeight_ne hp k) (hv k i))).mp
    rw [← separate_left c e v hk i]
    exact hU _ _ (ih k i (by omega))

theorem cyclic (hp : c.p.Coprime c.s) {e v : ℂ} (hv : Regular c e v)
    (U : Submodule ℂ (State c → ℂ)) (hU : Stable c e v U) (h0 : highest c ∈ U) :
    U = ⊤ := by
  apply top_unique
  intro w _
  have hs : ∑ a : State c, w a • ket c a.1 a.2 = w := by
    funext a
    simp [Finset.sum_apply,ket,Pi.single_apply]
  rw [← hs]
  exact U.sum_mem fun a _ => U.smul_mem _ (generated c hp hv U hU h0 _ a.1 a.2 le_rfl)

def Exchanges (e v : ℂ) (Z : Operator c) :=
  ∀ (t : ℂ) (x y : Bool), Z * left c e v t x y = right c e v t x y * Z

/-- Equality on the highest vector propagates by the common exchange relation. -/
theorem unique (hp : c.p.Coprime c.s) {e v : ℂ} (hv : Regular c e v)
    {X Y : Operator c} (hx : Exchanges c e v X) (hy : Exchanges c e v Y)
    (h0 : X *ᵥ highest c = Y *ᵥ highest c) : X = Y := by
  let U : Submodule ℂ (State c → ℂ) :=
    { carrier := {w | X *ᵥ w = Y *ᵥ w}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change X *ᵥ a = Y *ᵥ a at ha
        change X *ᵥ b = Y *ᵥ b at hb
        simp [mulVec_add,ha,hb]
      smul_mem' := by
        intro k a ha
        change X *ᵥ a = Y *ᵥ a at ha
        simp [mulVec_smul,ha] }
  have hu : Stable c e v U := by
    intro t w hw
    change X *ᵥ w = Y *ᵥ w at hw
    change X *ᵥ (left c e v t false true *ᵥ w) = Y *ᵥ (left c e v t false true *ᵥ w)
    rw [mulVec_mulVec,mulVec_mulVec,hx,hy,← mulVec_mulVec,← mulVec_mulVec,hw]
  have ht : U = ⊤ := cyclic c hp hv U hu h0
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  change w ∈ U
  rw [ht]
  exact Submodule.mem_top

theorem Exchanges.smul {e v : ℂ} {Z : Operator c} (h : Exchanges c e v Z) (a : ℂ) :
    Exchanges c e v (a • Z) := by
  intro t x y
  rw [smul_mul_assoc,mul_smul_comm,h]

#print axioms cyclic
#print axioms unique
end XXZ.StringsIX.Highest.Ends.Reading.Cyc
end
