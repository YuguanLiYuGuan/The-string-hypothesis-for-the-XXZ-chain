import AFZBase

/-! Meromorphic representatives of the boundary factors at a fixed end.
Only values on the regular part of the real axis are used. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.EndChart
open Lim
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {s c : ℂ → ℂ} {E : Set ℝ}

def Rep (Y : EndChart s c E) (f : ℝ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, MeromorphicAt g 0 ∧ ∀ x : ℝ, x ∉ E → 0 < |Y.y x| → g (Y.y x) = f x

namespace Rep
variable {Y : EndChart s c E} {f g : ℝ → ℂ}

theorem const (Y : EndChart s c E) (a : ℂ) : Y.Rep (fun _ => a) :=
  ⟨_,MeromorphicAt.const _ _,fun _ _ _ => rfl⟩

theorem congr (hf : Y.Rep f) (h : ∀ x, f x = g x) : Y.Rep g := funext h ▸ hf

theorem add (hf : Y.Rep f) (hg : Y.Rep g) : Y.Rep (fun x => f x + g x) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨fun z => F z + G z,hF.add hG,fun x hx hy => by simp only [ef x hx hy,eg x hx hy]⟩

theorem sub (hf : Y.Rep f) (hg : Y.Rep g) : Y.Rep (fun x => f x - g x) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨fun z => F z - G z,hF.sub hG,fun x hx hy => by simp only [ef x hx hy,eg x hx hy]⟩

theorem mul (hf : Y.Rep f) (hg : Y.Rep g) : Y.Rep (fun x => f x * g x) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨fun z => F z * G z,hF.mul hG,fun x hx hy => by simp only [ef x hx hy,eg x hx hy]⟩

theorem div (hf : Y.Rep f) (hg : Y.Rep g) : Y.Rep (fun x => f x / g x) := by
  obtain ⟨F,hF,ef⟩ := hf
  obtain ⟨G,hG,eg⟩ := hg
  exact ⟨fun z => F z / G z,hF.div hG,fun x hx hy => by simp only [ef x hx hy,eg x hx hy]⟩

theorem neg (hf : Y.Rep f) : Y.Rep (fun x => -f x) := by
  obtain ⟨F,hF,ef⟩ := hf
  exact ⟨fun z => -F z,hF.neg,fun x hx hy => by simp only [ef x hx hy]⟩

theorem prod {ι : Type*} {f : ι → ℝ → ℂ} (p : Finset ι) (hf : ∀ i, Y.Rep (f i)) :
    Y.Rep (fun x => ∏ i ∈ p, f i x) := by
  choose F hF he using hf
  exact ⟨fun z => ∏ i ∈ p, F i z, MeromorphicAt.fun_prod fun i _ => hF i,
    fun x hx hy => Finset.prod_congr rfl fun i _ => he i x hx hy⟩
end Rep

structure Sym (s c : ℂ → ℂ) : Prop where
  sn : ∀ z, s (-z) = -s z
  cn : ∀ z, c (-z) = c z
  dbl : ∀ z, s (2*z) = 2*s z*c z

theorem Sym.sinh : Sym Complex.sinh Complex.cosh :=
  ⟨Complex.sinh_neg,Complex.cosh_neg,fun z => by rw [two_mul, Complex.sinh_add]; ring⟩

theorem Sym.sin : Sym Complex.sin Complex.cos :=
  ⟨Complex.sin_neg,Complex.cos_neg,fun z => by rw [two_mul, Complex.sin_add]; ring⟩

theorem Sym.linear : Sym id (fun _ => 1) := ⟨fun _ => rfl, fun _ => rfl,fun z => by simp⟩

variable (Y : EndChart s c E)

theorem rep_s (a : ℂ) : Y.Rep (fun x => s (x/2+a)) := by
  refine ⟨fun z => Y.ss a z / Y.scale z,
    (Y.ss_an a).meromorphicAt.div Y.scale_an.meromorphicAt,fun x hx _ => ?_⟩
  simp only [Y.ss_eq a x hx, mul_div_cancel_left₀ _ (Y.scale_ne x hx)]

theorem rep_c (a : ℂ) : Y.Rep (fun x => c (x/2+a)) := by
  refine ⟨fun z => Y.cc a z / Y.scale z,
    (Y.cc_an a).meromorphicAt.div Y.scale_an.meromorphicAt,fun x hx _ => ?_⟩
  simp only [Y.cc_eq a x hx, mul_div_cancel_left₀ _ (Y.scale_ne x hx)]

theorem rep_s2 (h : Sym s c) (a : ℂ) : Y.Rep (fun x => s (x+a)) := by
  refine (((Rep.const Y 2).mul (Y.rep_s (a/2))).mul (Y.rep_c (a/2))).congr fun x => ?_
  rw [← h.dbl]
  congr 1
  ring

theorem rep_b (η : ℂ) (b : ℝ) (a : ℂ) :
    Y.Rep (fun x => bEnd s c η b (x/2+a)) :=
  (Y.rep_c a).sub (((Rep.const Y (2*b)).mul (Y.rep_s a)).div (Rep.const Y (s η)))

theorem rep_bneg (h : Sym s c) (η : ℂ) (b : ℝ) (a : ℂ) :
    Y.Rep (fun x => bEnd s c η b (-(x/2+a))) := by
  simp only [bEnd,h.sn,h.cn]
  exact (Y.rep_c a).sub (((Rep.const Y (2*b)).mul (Y.rep_s a).neg).div (Rep.const Y (s η)))

theorem rep_B (η : ℂ) (b g : ℝ) (a : ℂ) :
    Y.Rep (fun x => BEnd s c η b g (x/2+a)) :=
  (Y.rep_b η b a).mul (Y.rep_b η g a)

theorem rep_Bneg (h : Sym s c) (η : ℂ) (b g : ℝ) (a : ℂ) :
    Y.Rep (fun x => BEnd s c η b g (-(x/2+a))) :=
  (Y.rep_bneg h η b a).mul (Y.rep_bneg h η g a)

theorem rep_r (h : Sym s c) (η : ℂ) (b g : ℝ) (i : ℕ) (a : ℂ) :
    Y.Rep (fun x => rEnd s c η b g i (x+a)) := by
  simp only [rEnd,add_div,add_assoc]
  exact Rep.prod (f := fun (j : ℕ) x => BEnd s c η b g (x/2+(a/2+j*η)) /
      BEnd s c η b g (-(x/2+(a/2+j*η)))) (Finset.range i) fun j =>
    (Y.rep_B η b g _).div (Y.rep_Bneg h η b g _)

theorem rep_cOpen (h : Sym s c) (η : ℂ) (b g : ℝ) (i : ℕ) (a : ℂ) :
    Y.Rep (fun x => cOpen s c η b g i (x+a)) := by
  refine (((Y.rep_r h η b g i a).mul (Y.rep_s2 h (a+2*i*η))).div
    (Y.rep_Bneg h η b g (a/2+i*η))).congr fun x => ?_
  rw [cOpen,show ((x:ℂ)+a)/2+i*η = x/2+(a/2+i*η) by ring,
    show 2*((x:ℂ)/2+(a/2+i*η)) = x+(a+2*i*η) by ring]

#print axioms rep_cOpen
end XXZ.AnnalsGibbs.TBA.Bridge.Six.EndChart
end
