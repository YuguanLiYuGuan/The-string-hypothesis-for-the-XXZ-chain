import XXZ.Paper93BIDifferential
/-! Simplicity of every inverse image at the actual target f. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1300000

theorem attached_regular (ha : CT.Attached A B m d R f P) (hm : 2 ≤ m) (hd : d.Coprime m)
    (i : Word n) (u : auxiliaryFibre k (f i)) (hf : (f i).IsMonicOfDegree (2*k))
    (hp : P i = first u.val) :
    Function.Bijective (fderiv ℂ (auxiliaryMap k) u.val) := by
  obtain ⟨l,w,x,a,hx,hlift,hr,_,he,hp'⟩ := ha i
  have hl : l = k := by
    have h₁ : (first x.2.1).natDegree = l := (auxiliary_first _).natDegree_eq
    rw [←hp',hp] at h₁
    exact h₁.symm.trans (auxiliary_first u.val).natDegree_eq
  subst l
  let v : auxiliaryFibre k (f i) := ⟨x.2.1,Nat.zero_le _,Chart.member (Nat.zero_le k) _ he.symm⟩
  have huv : u = v := (fibreEquiv hf).injective (first_injective (hp.symm.trans hp'))
  have hb := centre_regular hm hd hx.bound hr
  have h₁ : v.val = (a (angle d m)).2.1 := by
    change x.2.1 = _
    rw [←hlift.initial]
    rfl
  rw [huv,h₁]
  exact hb

theorem group_regular (ha : CT.Attached A B m d R f P) (hm : 2 ≤ m) (hd : d.Coprime m)
    (a : CT.AuxiliaryGroups n (Set.range R) (Word n) f P) (g : Set.range R)
    (u : auxiliaryFibre (a.k g) (a.output g)) :
    Function.Bijective (fderiv ℂ (auxiliaryMap (a.k g)) u.val) := by
  obtain ⟨w,rfl⟩ := (a.fibre g).surjective u
  let i := a.index ⟨g,w⟩
  have hv : ∀ F : ℂ[X], f i = F → ∀ v : auxiliaryFibre (a.k g) F,
       F.IsMonicOfDegree (2*a.k g) → P i = first v.val →
       Function.Bijective (fderiv ℂ (auxiliaryMap (a.k g)) v.val) := by
    intro F heq v hf hp
    subst F
    exact attached_regular ha hm hd i v hf hp
  exact hv _ (a.target g w) _ (a.monic g) (a.solution g w)

end XXZ.Paper93B.Centre
