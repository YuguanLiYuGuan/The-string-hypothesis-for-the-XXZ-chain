import AFZOpBoundary
import AFGBoundary

/-! The factor rEnd and both diagonal boundary matrices are independent
of the chain length. The same power removes their poles in every entry. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.EndChart
open Lim IntegerGrid Set Metric
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {s c : ℂ → ℂ} {E : Set ℝ} (Y : EndChart s c E)

theorem rep_boundary (h : Sym s c) (η : ℂ) (b g : ℝ) (m : ℕ)
    (a : ℂ) (i j : Fin (m+1)) :
    Y.Rep (fun x => boundary s c η b g m ((x:ℂ)/2+a) i j) := by
  let p (l : ℕ) (x : ℝ) := (x:ℂ)/2+a+l*η
  have h₁ (l : ℕ) : Y.Rep (fun x => BEnd s c η b g (-p l x)) := by
    simpa only [p,add_assoc] using Y.rep_Bneg h η b g (a+l*η)
  have h₂ (r : ℝ) (l : ℕ) : Y.Rep (fun x => bEnd s c η r (-p l x)) := by
    simpa only [p,add_assoc] using Y.rep_bneg h η r (a+l*η)
  have h₃ (r : ℝ) (l : ℕ) : Y.Rep (fun x => bEnd s c η r (p l x)) := by
    simpa only [p,add_assoc] using Y.rep_b η r (a+l*η)
  have hs : Y.Rep (fun x => s (2*((x:ℂ)/2+a)+m*η)) := by
    refine (Y.rep_s2 h (2*a+m*η)).congr fun x => ?_
    congr 1
    ring
  exact ((hs.div (Rep.prod _ h₁)).mul
    ((Rep.prod (f := fun (l : ℕ) x => bEnd s c η b (-p (m-l) x)) (Finset.range i.val)
      (fun l => h₂ b (m-l))).mul
      (Rep.prod (f := fun (l : ℕ) x => bEnd s c η b (p (i.val+l+1) x)) (Finset.range (m-i.val))
        (fun l => h₃ b (i.val+l+1))))).mul
    ((Rep.prod (Finset.range j.val) (h₂ g)).mul (Rep.prod (Finset.range (m-j.val)) (h₃ g)))

theorem cap_boundary (h : Sym s c) (η : ℂ) (b g : ℝ) (k m : ℕ) (a : ℂ) :
    ∃ (d : ℕ) (C R : ℝ), 0 < C ∧ 0 < R ∧
    ∀ i j : Fin (m+1), ∃ f : ℂ → ℂ, DiscBound 1 C R f ∧
      ∀ x : ℝ, x ∉ E → 0 < |Y.y x| → f (Y.y x) =
        (Y.y x:ℂ)^d * (rEnd s c η b g k (x+a) *
          boundary s c η b g m ((x:ℂ)/2+(a/2+k*η)) i j) := by
  choose F hF he using fun ij : Fin (m+1) × Fin (m+1) =>
    (Y.rep_r h η b g k a).mul (Y.rep_boundary h η b g m (a/2+k*η) ij.1 ij.2)
  obtain ⟨d,hd⟩ := common_poles hF
  obtain ⟨C,R,hC,hR,hf⟩ := common_disc hd
  refine ⟨d,C,R,hC,hR,fun i j => ⟨fun z => z^d * F (i,j) z,⟨fun z hz =>
    (hf (i,j) z hz).1,fun z hz => ?_⟩,fun x hx hy => ?_⟩⟩
  · simpa only [Nat.cast_one,mul_one] using (hf (i,j) z hz).2.1
  · simp only [he (i,j) x hx hy]

#print axioms cap_boundary
end XXZ.AnnalsGibbs.TBA.Bridge.Six.EndChart
end
