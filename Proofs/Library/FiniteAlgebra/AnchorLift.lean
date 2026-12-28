import XXZ.PhaseThreeAnchorDet
import XXZ.PhaseThreePrimitiveLimit

/-! The asymptotic exponent of an individual row may depend on the
column. In a determinant all rows must ultimately use the same vector
of column weights. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor
open Step33 Step37 Comparison
variable {n : ℕ}
local notation "I" => Word n

def Reads (p : ℕ → Frame n) (w : I → ℤ) (y : I → ℂ) : Prop :=
  ∃ f : Line n → ℂ, Realized f ∧
    ∀ b, Tendsto (fun i => ((p i).line b).q ^ (-w b) * f ((p i).line b)) atTop (𝓝 (y b))

abbrev Test (p : ℕ → Frame n) (w : I → ℤ) := Lift (Reads p w)

namespace Test
variable {p : ℕ → Frame n} {w z : Word n → ℤ} {x y : Word n → ℂ}

theorem one (p : ℕ → Frame n) : Test p 0 1 := by
  refine .basic ⟨_,Realized.one,fun b => ?_⟩
  simpa using (tendsto_const_nhds (x := (1:ℂ)) (f := (atTop : Filter ℕ)))

theorem product (hx : Test p w x) (hy : Test p z y) : Test p (w + z) (x * y) := by
  induction hx with
  | add _ _ ia ib => rw [add_mul]; exact .add ia ib
  | mul hc _ ia => rw [smul_mul_assoc]; exact .mul hc ia
  | @basic x hx =>
    induction hy with
    | add _ _ ia ib => rw [mul_add]; exact .add ia ib
    | mul hc _ ia => rw [mul_smul_comm]; exact .mul hc ia
    | basic hy =>
      obtain ⟨f,hf,ha⟩ := hx
      obtain ⟨g,hg,hb⟩ := hy
      refine .basic ⟨_,hf.mul hg,fun b => ?_⟩
      apply ((ha b).mul (hb b)).congr'
      filter_upwards with i
      rw [Pi.add_apply,neg_add,zpow_add₀ ((p i).line b).q_ne]
      ring

theorem power (hx : Test p w x) (m : ℕ) : Test p (m • w) (x ^ m) := by
  induction m with
  | zero => rw [pow_zero,zero_smul]; exact one p
  | succ m ih => rw [pow_succ,add_smul,one_smul]; exact product ih hx

theorem all {κ : Type} (s : Finset κ) {u : κ → I → ℤ} {v : κ → I → ℂ}
    (h : ∀ i ∈ s, Test p (u i) (v i)) :
    Test p (∑ i ∈ s, u i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact one p
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact product (h i (mem_insert_self i s)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem shift (hx : Test p w x) (k : ℤ) : Test p (fun b => w b + k) x := by
  induction hx with
  | add _ _ ia ib => exact .add ia ib
  | mul hc _ ia => exact .mul hc ia
  | basic hx =>
    obtain ⟨f,hf,ha⟩ := hx
    refine .basic ⟨_,hf.mul (Realized.qpow k),fun b => ?_⟩
    apply (ha b).congr'
    filter_upwards with i
    rw [← mul_assoc, mul_right_comm _ (f _), ← zpow_add₀ ((p i).line b).q_ne]
    congr 2
    ring

theorem truncate (hx : Test p w x) (hp : Tendsto (fun i => (p i).q) atTop (𝓝 0))
    (h : ∀ b, z b ≤ w b) :
    Test p z (fun b => if z b = w b then x b else 0) := by
  induction hx with
  | @add x y _ _ ia ib =>
    convert Lift.add ia ib using 1
    ext b
    simp only [Pi.add_apply]
    split <;> simp
  | @mul x c hc _ ia =>
    convert Lift.mul hc ia using 1
    ext b
    simp only [Pi.smul_apply]
    split <;> simp
  | basic hx =>
    obtain ⟨f,hf,ha⟩ := hx
    refine .basic ⟨f,hf,fun b => ?_⟩
    dsimp only
    rcases (h b).eq_or_lt with he|hl
    · rw [he,if_pos rfl]
      exact ha b
    rw [if_neg hl.ne]
    let d := w b-z b
    have hd : 0 < d := sub_pos.mpr hl
    have ht := (hp.pow d.toNat).mul (ha b)
    rw [zero_pow (by omega : d.toNat ≠ 0),zero_mul] at ht
    apply ht.congr'
    filter_upwards with i
    rw [← Frame.q_eq (p i) b,← zpow_natCast,Int.toNat_of_nonneg hd.le,← mul_assoc,
      ← zpow_add₀ ((p i).line b).q_ne,show d + -w b = -z b by dsimp [d];ring]

end Test
end XXZ.Step61.Fixed.Anchor

