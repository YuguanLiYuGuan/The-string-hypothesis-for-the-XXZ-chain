import XXZ.BetheFusedVector
import Mathlib.Tactic.FieldSimp

/-! The spin coordinates of the double row and its normalization.
Adapted from ../lean/XXZ/BetheFusedSpinRow.lean through the action
on the product of singlets. -/

noncomputable section
open Complex Function XXZ.Bethe
namespace XXZ.BetheFusion.FusedVector

attribute [local implicit_reducible] Config

def spinBit : (n : ℕ) → Config n → Fin n → Bool → Bool
  | 0, _, i => i.elim0
  | n+1, p, j => Fin.cases (fun b => if b then p.1 else p.2.1)
      (fun i => spinBit n p.2.2 i) j

def pairedSites {I : Type*} : (n : ℕ) → (Fin n → Bool → I) → List I
  | 0, _ => []
  | n+1, b => b 0 false :: b 0 true :: pairedSites n (fun i => b i.succ)

@[simp] theorem pairedSites_length {I : Type*} (n : ℕ) (b : Fin n → Bool → I) :
    (pairedSites n b).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairedSites,ih]; omega

variable {I : Type*} [DecidableEq I]

structure Chart {n : ℕ} (a : I) (b : Fin n → Bool → I) (g : Bool → Config n → I → Bool)
    : Prop where
  aux : ∀ s p, g s p a=s
  phys : ∀ s p i r, g s p (b i r)=spinBit n p i r
  fixed : ∀ k, k ≠ a → (∀ i r, k ≠ b i r) → ∀ s p t q, g s p k=g t q k

private theorem tailChart {n : ℕ} {a : I} {b : Fin (n+1) → Bool → I}
    {g : Bool → Config (n+1) → I → Bool} (H : Chart a b g) (x y : Bool) :
    Chart a (fun i : Fin n => b i.succ) (fun s p => g s (x,y,p)) where
  aux s p := H.aux s _
  phys s p i r := H.phys s _ i.succ r
  fixed k ka hi s p t q := by
    by_cases hv : ∃ r, k=b 0 r
    · obtain ⟨r,rfl⟩ := hv
      simp only [H.phys,spinBit,Fin.cases_zero]
    · apply H.fixed _ ka
      intro i r
      exact Fin.cases (fun e => hv ⟨r,e⟩) (fun j => hi j r) i

private theorem swap_head {n : ℕ} {a : I} {b : Fin (n+1) → Bool → I}
    {g : Bool → Config (n+1) → I → Bool} (H : Chart a b g)
    (r s : Bool) (v : Bool → Bool) (p : Config n) :
    g s (v true,v false,p) ∘ Equiv.swap a (b 0 r) =
      g (v r) (update v r s true,update v r s false,p) := by
  have q (v' : Bool → Bool) (p' : Config n) (k : Bool) :
      spinBit (n+1) (v' true,v' false,p') 0 k = v' k := by cases k <;> rfl
  funext k
  by_cases ka : k=a
  · subst k; simp [H.aux,H.phys,q]
  by_cases kb : k=b 0 r
  · subst k; simp [H.aux,H.phys,q]
  simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne ka kb]
  by_cases hi : ∃ j r', k = b j r'
  · obtain ⟨j,r',rfl⟩ := hi
    simp only [H.phys]
    revert kb
    refine Fin.cases ?_ (fun _ _ => rfl) j
    intro kb
    simp only [q]
    by_cases eq : r'=r
    · subst r'; exact False.elim (kb rfl)
    · simp [eq]
  · exact H.fixed _ ka (fun i r eq => hi ⟨i,r,eq⟩) _ _ _ _

private def rawR (a b : I) (η u : ℂ) (w : SpinAmplitudes I) : SpinAmplitudes I :=
  fun x => if x a=x b then sinh (u+η)*w x
    else sinh u*w x+sinh η*w (x ∘ Equiv.swap a b)

private def rawRow (a : I) (η : ℂ) (δ : I → ℂ) :
    List I → ℂ → SpinAmplitudes I → SpinAmplitudes I
  | [], _, w => w
  | b::bs, u, w => rawR a b η (u-δ b) (rawRow a η δ bs u (rawR a b η (u+δ b) w))

private def cut {n : ℕ} (g : Bool → Config (n+1) → I → Bool)
    (w : SpinAmplitudes I) (p : Config n) : Amplitude :=
  fun s x y => w (g s (x,y,p))

private theorem cut_first {n : ℕ} {a : I} {b : Fin (n+1) → Bool → I}
    {g : Bool → Config (n+1) → I → Bool} (H : Chart a b g) (η u : ℂ)
    (w : SpinAmplitudes I) (p : Config n) :
    cut g (rawR a (b 0 true) η u w) p =
      first (sinh (u+η)) (sinh u) (sinh η) (cut g w p) := by
  funext s x y
  have sw := swap_head H true s (fun z => if z then x else y) p
  simp [Function.update] at sw
  simp [cut, first, rawR, H.aux, H.phys, spinBit,sw]

private theorem cut_second {n : ℕ} {a : I} {b : Fin (n+1) → Bool → I}
    {g : Bool → Config (n+1) → I → Bool} (H : Chart a b g) (η u : ℂ)
    (w : SpinAmplitudes I) (p : Config n) :
    cut g (rawR a (b 0 false) η u w) p =
      second (sinh (u+η)) (sinh u) (sinh η) (cut g w p) := by
  funext s x y
  have sw := swap_head H false s (fun z => if z then x else y) p
  simp [Function.update] at sw
  simp [cut, second, rawR, H.aux, H.phys, spinBit,sw]

private theorem pullback_rawRow {n : ℕ} {a : I} {b : Fin n → Bool → I}
    {g : Bool → Config n → I → Bool} (H : Chart a b g) (η u : ℂ) (t : Fin n → ℂ)
    (δ : I → ℂ) (hc : ∀ i, δ (b i false)=t i ∧ δ (b i true)=t i+η)
    (w : SpinAmplitudes I) :
    (fun s p => rawRow a η δ (pairedSites n b) u w (g s p)) =
      row η n t u (fun s p => w (g s p)) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    let v := rawR a (b 0 true) η (u+δ (b 0 true)) (rawR a (b 0 false) η (u+δ (b 0 false)) w)
    let V := rawRow a η δ (pairedSites n (fun i => b i.succ)) u v
    have ei (p : Config n) : cut g v p = incoming η u (t 0) (cut g w p) := by
      dsimp only [v]
      rw [cut_first H,cut_second H,(hc 0).1,(hc 0).2]
      simp [incoming,add_assoc]
    have eo (p : Config n) :
        cut g (rawR a (b 0 false) η (u-δ (b 0 false))
          (rawR a (b 0 true) η (u-δ (b 0 true)) V)) p =
          outgoing η u (t 0) (cut g V p) := by
      rw [cut_second H,cut_first H,(hc 0).1,(hc 0).2]
      simp [outgoing,sub_add_eq_sub_sub]
    have mid (p : Config n) : cut g V p = fun s x y =>
        row η n (fun i => t i.succ) u (fun r z => incoming η u (t 0) (cut g w z) r x y) s p := by
      funext s x y
      have e := congrFun (congrFun
        (ih (tailChart H x y) (fun i => t i.succ) (fun i => hc i.succ) v) s) p
      change V (g s (x,y,p)) = _ at e
      rw [show (fun r z => v (g r (x,y,z))) =
          (fun r z => incoming η u (t 0) (cut g w z) r x y) from
        funext fun r => funext fun z => congrFun (congrFun (congrFun (ei z) r) x) y] at e
      exact e
    funext s p
    obtain ⟨x,y,z⟩ := p
    have out := eo z
    rw [mid] at out
    exact congrFun (congrFun (congrFun out s) x) y

private theorem rawR_eq (a b : I) (η u : ℂ) (hη : sinh η ≠ 0) (w : SpinAmplitudes I) :
    rawR a b η u w = fun x => sinh η*localR a b η u w x := by
  funext x
  by_cases h : x a=x b <;> simp [rawR,localR,swapSpin,h] <;> field_simp

private theorem localR_scale (a b : I) (η u k : ℂ) (w : SpinAmplitudes I) :
    localR a b η u (fun x => k*w x) = fun x => k*localR a b η u w x := by
  funext x
  by_cases h : x a=x b <;> simp [localR,swapSpin,h] <;> ring

private theorem physical_row_scale (a : I) (η u k : ℂ) (δ : I → ℂ) (bs : List I)
    (w : SpinAmplitudes I) :
    inhomogeneousSpinRow a η δ bs u (fun x => k*w x) =
      fun x => k*inhomogeneousSpinRow a η δ bs u w x := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih => simp only [inhomogeneousSpinRow,localR_scale,ih]

private theorem rawRow_eq (a : I) (η u : ℂ) (hη : sinh η ≠ 0) (δ : I → ℂ)
    (bs : List I) (w : SpinAmplitudes I) :
    rawRow a η δ bs u w = fun x =>
      sinh η ^ (2*bs.length)*inhomogeneousSpinRow a η δ bs u w x := by
  induction bs generalizing w with
  | nil => simp [rawRow,inhomogeneousSpinRow]
  | cons b bs ih =>
    simp only [rawRow,inhomogeneousSpinRow,rawR_eq _ _ _ _ hη,ih,physical_row_scale,localR_scale,
      List.length_cons,Nat.mul_add,Nat.mul_one,pow_add]
    funext x; ring

/-- Pullback of the project's normalized inhomogeneous double row to any
ordered set of paired spin coordinates, allowing fixed spectator sites. -/
theorem physical_row_in_pair_coordinates {n : ℕ} {a : I} {b : Fin n → Bool → I}
    {g : Bool → Config n → I → Bool} (H : Chart a b g) (η u : ℂ) (hη : sinh η ≠ 0)
    (t : Fin n → ℂ) (δ : I → ℂ) (hc : ∀ i, δ (b i false)=t i ∧ δ (b i true)=t i+η)
    (w : SpinAmplitudes I) :
    (fun s p => sinh η ^(4*n) * inhomogeneousSpinRow a η δ (pairedSites n b) u w (g s p)) =
      row η n t u (fun s p => w (g s p)) := by
  have eq := pullback_rawRow H η u t δ hc w
  simp only [rawRow_eq _ _ _ hη,pairedSites_length] at eq
  convert eq using 1
  ring_nf

def pack : (n : ℕ) → (Fin n → Bool → Bool) → Config n
  | 0, _ => ()
  | n+1, x => (x 0 true,x 0 false,pack n (fun i => x i.succ))

@[simp] theorem spinBit_pack (n : ℕ) (x : Fin n → Bool → Bool) (i : Fin n) (r : Bool) :
    spinBit n (pack n x) i r=x i r := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih => refine Fin.cases ?_ (fun j => ih (fun k => x k.succ) j) i
                 cases r <;> rfl

@[simp] theorem pack_spinBit (n : ℕ) (p : Config n) : pack n (spinBit n p)=p := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨x,y,z⟩ := p; exact congrArg (fun p' => (x,y,p')) (ih z)

def configBits {n : ℕ} (e : Fin n × Bool ≃ I) (p : Config n) (j : I) : Bool :=
  spinBit n p (e.symm j).1 (e.symm j).2

def spinConfig {n : ℕ} (e : Fin n × Bool ≃ I) (x : I → Bool) :=
  pack n (fun i r => x (e (i,r)))

omit [DecidableEq I] in
@[simp] theorem configBits_spinConfig {n : ℕ} (e : Fin n × Bool ≃ I) (x : I → Bool) :
    configBits e (spinConfig e x)=x := by
  funext j; simp [configBits,spinConfig]

omit [DecidableEq I] in
@[simp] theorem spinConfig_configBits {n : ℕ} (e : Fin n × Bool ≃ I) (p : Config n) :
    spinConfig e (configBits e p)=p := by simp [spinConfig,configBits,pack_spinBit]

omit [DecidableEq I] in
private theorem pairChart {n : ℕ} (e : Fin n × Bool ≃ I) :
    Chart (none : Option I) (fun i r => some (e (i,r)))
      (fun s p => addAux s (configBits e p)) where
  aux s p := rfl
  phys s p i r := by simp [addAux,configBits]
  fixed k ka hi := by
    obtain _|j := k
    · exact (ka rfl).elim
    · exact (hi (e.symm j).1 (e.symm j).2 (by simp)).elim

def pairShifts {n : ℕ} (e : Fin n × Bool ≃ I) (η : ℂ) (t : Fin n → ℂ) (j : I) : ℂ :=
  if (e.symm j).2 then t (e.symm j).1+η else t (e.symm j).1

def physicalRow {n : ℕ} (e : Fin n × Bool ≃ I) (η : ℂ) (t : Fin n → ℂ) (u : ℂ) :=
  inhomogeneousSpinRow (none : Option I) η (Option.elim' 0 (pairShifts e η t))
    (pairedSites n (fun i r => some (e (i,r)))) u

theorem physicalRow_eq {n : ℕ} (e : Fin n × Bool ≃ I) {η : ℂ} (hη : sinh η ≠ 0)
    (t : Fin n → ℂ) (u : ℂ) (w : SpinAmplitudes (Option I)) (s : Bool) (p : Config n) :
    sinh η^(4*n)*physicalRow e η t u w (addAux s (configBits e p)) =
      row η n t u (fun r q => w (addAux r (configBits e q))) s p := by
  apply congrFun (congrFun (physical_row_in_pair_coordinates (pairChart e) η u hη t
    (Option.elim' 0 (pairShifts e η t)) (fun i => by simp [pairShifts]) w) s) p

def physStage {n : ℕ} (e : Fin n × Bool ≃ I) (k : ℕ) (x : I → Bool) : ℂ :=
  stage n k (spinConfig e x)

/-- The full product of singlets is an eigenvector of each diagonal
auxiliary matrix element at every spectral parameter. The off-diagonal
elements annihilate it. This formula retains an arbitrary auxiliary spinor. -/
theorem physicalRow_on_singlets {n : ℕ} (e : Fin n × Bool ≃ I) {η : ℂ}
    (hη : sinh η ≠ 0) (t : Fin n → ℂ) (u : ℂ) (w : Aux) (s : Bool) (x : I → Bool) :
    physicalRow e η t u (fun z => w (z none)*physStage e 0 (fun j => z (some j)))
      (addAux s x) =
      (scatterWeight η u n t / sinh η^(4*n)) * w s * physStage e 0 x := by
  have eq := physicalRow_eq e hη t u
    (fun z => w (z none)*physStage e 0 (fun j => z (some j))) s (spinConfig e x)
  simp only [configBits_spinConfig,physStage,addAux,spinConfig_configBits,row_on_singlets] at eq
  unfold physStage
  apply (mul_left_cancel₀ (pow_ne_zero (4*n) hη))
  rw [eq]
  field_simp

end XXZ.BetheFusion.FusedVector
