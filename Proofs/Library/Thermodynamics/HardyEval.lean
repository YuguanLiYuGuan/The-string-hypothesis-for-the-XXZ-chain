import XXZ.FcJetDirection

/-! Ordered polynomial identities modulo the square of a unilateral
shift. The first jet need not be constructed in a holomorphic basis. -/
noncomputable section
open scoped InnerProductSpace
namespace XXZ.Step65.Hardy
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
local notation "Op" => H →L[ℂ] H
variable {J M S : H →L[ℂ] H}

open Step37
variable {ι : Type}

def act (X : ι → Op) : FcExpr ι → Op
  | .const c => c • 1
  | .var i => X i
  | .add p q => act X p + act X q
  | .mul p q => act X p * act X q

variable {X : ι → H →L[ℂ] H} {b : ι → ℂ} {P : Submodule ℂ H} {U : H →L[ℂ] H}
variable {C : H →ₗ[ℂ] ℂ}

def Acts (X U : Op) (P : Submodule ℂ H) (C : H →ₗ[ℂ] ℂ) (b : ℂ) : Prop :=
  ∀ y ∈ P, X y ∈ P ∧ X (U y) = U (X y) ∧ C (X y) = b * C y

theorem acts (h : ∀ i, Acts (X i) U P C (b i)) (p : FcExpr ι) :
    Acts (act X p) U P C (p.eval b) := by
  induction p with
  | const c =>
    intro y hy
    change c • y ∈ P ∧ c • U y = U (c • y) ∧ C (c • y) = c * C y
    exact ⟨P.smul_mem c hy,(map_smul U c y).symm,map_smul C c y⟩
  | var i => exact h i
  | add p q hp hq =>
    intro y hy
    obtain ⟨ha,hb,hc⟩ := hp y hy
    obtain ⟨hd,he,hf⟩ := hq y hy
    simp only [act,FcExpr.eval,add_apply,hb,he,map_add,hc,hf,add_mul,
      P.add_mem ha hd,and_self]
  | mul p q hp hq =>
    intro y hy
    obtain ⟨ha,hb,hc⟩ := hq y hy
    obtain ⟨hd,he,hf⟩ := hp _ ha
    change act X p (act X q y) ∈ P ∧ act X p (act X q (U y)) = U (act X p (act X q y)) ∧
      C (act X p (act X q y)) = p.eval b * q.eval b * C y
    exact ⟨hd,by rw [hb,he],by rw [hf,hc,mul_assoc]⟩

theorem first [Fintype ι] (h : ∀ i, Acts (X i) U P C (b i))
    {f : H} {v : ι → H} (hv : ∀ i, v i ∈ P)
    (hf : ∀ i, X i f = b i • f + U (v i)) (p : FcExpr ι) :
    ∃ D : (ι → ℂ) →L[ℂ] ℂ, HasStrictFDerivAt p.eval D b ∧
      ∃ w ∈ P, act X p f = p.eval b • f + U w ∧ C w = D (C ∘ v) := by
  induction p with
  | const c =>
    exact ⟨0, hasStrictFDerivAt_const c b,0,P.zero_mem,by simp [act,FcExpr.eval], by simp⟩
  | var i => exact ⟨_,hasStrictFDerivAt_apply i b,v i,hv i,hf i,rfl⟩
  | add p q hp hq =>
    obtain ⟨D,hD,x,hx,he,hl⟩ := hp
    obtain ⟨E,hE,y,hy,hg,hm⟩ := hq
    refine ⟨_,hD.add hE,x+y,P.add_mem hx hy,?_,?_⟩
    · change act X p f + act X q f = (p.eval b + q.eval b) • f + U (x+y)
      rw [he,hg,add_smul,map_add]
      abel
    · change C (x+y) = D (C ∘ v) + E (C ∘ v)
      rw [map_add,hl,hm]
  | mul p q hp hq =>
    obtain ⟨D,hD,x,hx,he,hl⟩ := hp
    obtain ⟨E,hE,y,hy,hg,hm⟩ := hq
    obtain ⟨ha,hb,hc⟩ := acts h p _ hy
    refine ⟨_,hD.mul hE,act X p y + q.eval b • x,P.add_mem ha (P.smul_mem _ hx),?_,?_⟩
    · change act X p (act X q f) = (p.eval b * q.eval b) • f + U _
      rw [hg,map_add,map_smul,hb,he,smul_add,smul_smul,mul_comm (q.eval b),map_add,map_smul]
      abel
    · change C (act X p y + q.eval b • x) = p.eval b * E (C ∘ v) + q.eval b * D (C ∘ v)
      rw [map_add,map_smul,hc,hm,hl,smul_eq_mul]

end XXZ.Step65.Hardy
end
