import XXZ.Paper93BICommon
import XXZ.Paper93BWronskian

/-! At the homogeneous target the coprimality condition holds for the
entire fibre. In particular simplicity of f itself is unconditional.
No assertion about an open ball of prescribed radius is used here. -/
noncomputable section
open Polynomial
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Site
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}

theorem ordinary_pair {x : Param n m k 0} (hm : 0 < m)
    (hc : IsCoprime (first x.2.1) (companion d x)) :
    IsCoprime (first x.2.1) (second ordinary x.2.1) := by
  rw [companion_eq hm (Nat.zero_le k),centerV,restore,fixCoeff] at hc
  obtain ⟨a,b,he⟩ := hc
  generalize (Chart.monic x.1 * _).coeff (n-0*m) = c at he
  refine ⟨a-b*Polynomial.C c,b*Polynomial.C (-(-1:ℂ)^d),?_⟩
  linear_combination he

theorem attached_coprime (ha : CT.Attached A B m d R f P) (hm : 0 < m)
    (i : Word n)
    (u : polynomialFibre k (f i)) (hp : P i = u.val.1) : IsCoprime u.val.1 u.val.2 := by
  obtain ⟨l,w,x,a,hx,_,_,_,he,hp'⟩ := ha i
  have hl : l = k := by
    have h₁ : (first x.2.1).natDegree = l := (auxiliary_first _).natDegree_eq
    rw [←hp',hp] at h₁
    exact h₁.symm.trans u.property.1.natDegree_eq
  subst l
  let v : polynomialFibre k (f i) :=
    ⟨(first x.2.1,second ordinary x.2.1),auxiliary_first _,auxiliary_second _,
     (auxiliary_centre _).symm.trans he.symm⟩
  have huv : u = v := first_injective (hp.symm.trans hp')
  rw [huv]
  exact ordinary_pair (x:=x) hm hx.coprime

theorem group_coprime (ha : CT.Attached A B m d R f P) (hm : 0 < m)
    (a : CT.AuxiliaryGroups n (Set.range R) (Word n) f P) (g : Set.range R)
    (u : polynomialFibre (a.k g) (a.output g)) : IsCoprime u.val.1 u.val.2 := by
  obtain ⟨w,rfl⟩ := ((a.fibre g).trans (fibreEquiv (a.monic g))).surjective u
  let i := a.index ⟨g,w⟩
  have he : f i = a.output g := a.target g w
  have hv : ∀ F : ℂ[X], f i = F → ∀ v : polynomialFibre (a.k g) F,
      P i = v.val.1 → IsCoprime v.val.1 v.val.2 := by
    intro F heq v hp
    subst F
    exact attached_coprime ha hm i v hp
  exact hv _ he _ (a.solution g w)

theorem attached_simple (hr : CT.Realized A τ m d R f P)
    (ha : CT.Attached A B m d R f P) (hm : 0 < m) (i : Word n) :
    ∃ k : ℕ, k ≤ n ∧ (f i).IsMonicOfDegree (2*k) ∧
      (∀ u : polynomialFibre k (f i), IsCoprime u.val.1 u.val.2) ∧
      ∀ z, (f i).IsRoot z → (derivative (f i)).eval z ≠ 0 := by
  obtain ⟨a,_⟩ := hr.2.2
  obtain ⟨⟨g,w⟩,rfl⟩ := a.index.surjective i
  rw [a.target g w]
  have hh := group_coprime ha hm a g
  exact ⟨a.k g,a.bound g,a.monic g,hh,roots_simple (a.monic g) hh⟩

end XXZ.Paper93B.Centre
